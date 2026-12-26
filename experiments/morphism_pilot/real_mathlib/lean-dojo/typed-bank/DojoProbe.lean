import Lean
open Lean Meta Elab Tactic
namespace DojoReplay

def headName (e : Expr) : Name :=
  match e.getAppFn with
  | .const n _ => n
  | _ => .anonymous

def isForallExpr (e : Expr) : Bool :=
  match e with
  | .forallE .. => true
  | _ => false

partial def mentions (e : Expr) (pred : Name → Bool) : Bool :=
  match e with
  | .const n _ => pred n
  | .app f a => mentions f pred || mentions a pred
  | .lam _ t b _ | .forallE _ t b _ => mentions t pred || mentions b pred
  | .letE _ t v b _ => mentions t pred || mentions v pred || mentions b pred
  | .mdata _ b | .proj _ _ b => mentions b pred
  | _ => false

def features : TacticM (Array Int) := do
  let gs ← getUnsolvedGoals
  if gs.isEmpty then return #[0,0,0,0,0,0,0,0,0,0,0,0]
  gs.head!.withContext do
    let t ← instantiateMVars (← gs.head!.getType)
    let args := t.getAppArgs
    let mut eq := false
    let mut andLocal := false
    let mut orLocal := false
    let isSet := fun (n : Name) => n.toString.startsWith "Set." || n == `Membership.mem
    let isMul := fun (n : Name) => n == `HMul.hMul || n == `Mul.mul
    let mut set := mentions t isSet
    let mut mul := mentions t isMul
    let mut hasL := false
    let mut hasR := false
    for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      eq := eq || ty == t
      andLocal := andLocal || headName ty == `And
      orLocal := orLocal || headName ty == `Or
      set := set || mentions ty isSet
      mul := mul || mentions ty isMul
      if headName t == `Or then
        hasL := hasL || ty == args[0]!
        hasR := hasR || ty == args[1]!
    return #[if isForallExpr t then 1 else 0, if headName t == `And then 1 else 0,
      if headName t == `Or then 1 else 0, if headName t == `Eq then 1 else 0,
      if eq then 1 else 0, if andLocal then 1 else 0, if orLocal then 1 else 0,
      if set then 1 else 0, if mul then 1 else 0, if gs.length > 1 then 1 else 0,
      if hasL then 1 else 0, if hasR then 1 else 0]

def bank : Array String := #["intro", "constructor", "left", "right", "assumption",
    "rfl", "symm", "contradiction", "casesm _ ∧ _", "casesm _ ∨ _",
    "simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff] at *",
    "simp only [mul_assoc, mul_one, one_mul] at *", "apply_assumption", "simp", "omega", "solve_by_elim"]

def tryAction (action : String) : TacticM Bool := do
  match Parser.runParserCategory (← getEnv) `tactic action with
  | .error _ => return false
  | .ok stx =>
    try
      withoutRecover (evalTactic stx)
      return true
    catch _ => return false

def certify (g : MVarId) : TacticM Bool := g.withContext do
  let xs := (← getLCtx).getFVars
  let p ← instantiateMVars (mkMVar g)
  let t ← instantiateMVars (← g.getType)
  let proof ← instantiateMVars (← mkLambdaFVars xs p)
  let typ ← instantiateMVars (← mkForallFVars xs t)
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars || proof.hasSorry ||
      typ.hasMVar || typ.hasFVar || typ.hasLooseBVars || typ.hasSorry then return false
  let levels := (Lean.collectLevelParams (Lean.collectLevelParams {} typ) proof).params.toList
  let decl : Declaration := .thmDecl {name := `DojoReplay.certificate, levelParams := levels, type := typ, value := proof}
  match (← getEnv).addDeclCore 0 decl with
  | .ok _ => return true
  | .error _ => return false

def allCertified (roots : List MVarId) : TacticM Bool := do
  if !(← getUnsolvedGoals).isEmpty then return false
  for g in roots do
    unless ← certify g do return false
  return true


partial def conclusion (e : Expr) (n : Nat := 0) : Expr × Nat :=
  match e with
  | .forallE _ _ b _ => conclusion b (n+1)
  | .mdata _ b => conclusion b n
  | _ => (e,n)

structure Premise where
  label : String
  isLocal : Bool
  exactTy : Bool
  headMatch : Bool
  lhsHit : Bool
  rhsHit : Bool
  arity : Nat
  resultHead : String
  priority : Nat
  deriving Inhabited

def premise (label : String) (isLocal : Bool) (ty target : Expr) : Option Premise := Id.run do
  let (res, arity) := conclusion ty
  let eq := ty == target
  let hn := headName res
  let hm := hn != .anonymous && hn == headName target
  let args := res.getAppArgs
  let lh := if hn == `Eq && args.size == 3 then headName args[1]! else .anonymous
  let rh := if hn == `Eq && args.size == 3 then headName args[2]! else .anonymous
  let lhs := lh != .anonymous && mentions target (· == lh)
  let rhs := rh != .anonymous && mentions target (· == rh)
  if !(eq || hm || lhs || rhs) then return none
  let priority := (if eq then 200 else 0) + (if hm then 50 else 0) +
    (if lhs || rhs then 30 else 0) + (if isLocal then 12 else 0) + (12 - min 12 arity)
  return some ⟨label,isLocal,eq,hm,lhs,rhs,arity,hn.toString,priority⟩

def better (a b : Premise) : Bool :=
  a.priority > b.priority || (a.priority == b.priority && a.label < b.label)

structure Candidate where
  tactic : String
  kind : String
  origin : String
  ty : String
  fs : Array Int
  priority : Nat
  exactMatch : Nat
  deriving Inhabited

def bit (b : Bool) : Int := if b then 1 else 0

def candidateBank (fs : Array Int) : TacticM (Array Candidate) := do
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let mut ls : Array Premise := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        let ty ← instantiateMVars d.type
        if let some p := premise d.userName.toString true ty target then
          ls := ls.push p
    let gs := (← getEnv).constants.fold (fun (acc : Array Premise) n ci =>
      match ci with
      | .thmInfo _ =>
        let label := n.toString
        if label.startsWith "_private" || label.startsWith "DojoReplay." || label.contains '✝' then acc
        else match premise ("_root_." ++ label) false ci.type target with
          | none => acc
          | some p =>
            if acc.size < 12 then (acc.push p).qsort better
            else if better p acc[acc.size-1]! then (acc.pop.push p).qsort better else acc
      | _ => acc) #[]
    let ps := ((ls.qsort better).toList.take 8 ++ gs.toList.take 8)
    let mut out : Array Candidate := #[]
    for p in ps do
      let xs := fs ++ #[bit p.isLocal, bit p.exactTy, bit p.headMatch, bit p.lhsHit, Int.ofNat p.arity, bit p.rhsHit]
      let origin := if p.isLocal then "local" else "global"
      let score := if p.exactTy then 110 else if p.headMatch then 45 else 30
      if p.headMatch || p.exactTy then
        out := out.push ⟨"exact " ++ p.label, "exact", origin,p.resultHead,xs,score,if p.exactTy then 1 else 0⟩
        out := out.push ⟨"apply " ++ p.label,"apply",origin,p.resultHead,xs,score,0⟩
        if p.arity > 0 then
          out := out.push ⟨"refine " ++ p.label ++ " ?_","refine",origin,p.resultHead,xs,score,0⟩
      if p.lhsHit then
        out := out.push ⟨"rw [" ++ p.label ++ "]","rw",origin,p.resultHead,xs,30,0⟩
      if p.rhsHit then
        out := out.push ⟨"rw [← " ++ p.label ++ "]","rw",origin,p.resultHead,xs,30,0⟩
    return out.extract 0 32

def boundedAction (action : String) : TacticM Bool :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000000 }) (Core.withCurrHeartbeats (tryAction action))

elab "dojo_probe " id:str : tactic => do
  let roots ← getUnsolvedGoals
  if roots.isEmpty then return
  let orig ← Tactic.saveState
  let fs ← features
  let mut printed : List String := []
  for g in roots do
    printed := printed ++ [toString (← ppGoal g)]
  IO.println s!"DOJO_STATE {id.getString} {(Json.str (String.intercalate "\n\n" printed)).compress}"
  let hgen ← IO.getNumHeartbeats
  let typed ← candidateBank fs
  let gen := (← IO.getNumHeartbeats) - hgen
  let static := bank.map (fun s => Candidate.mk s s "static" "" (fs ++ #[0,0,0,0,0,0]) 0 0)
  let all := static ++ typed
  IO.println s!"DOJO_COUNT {id.getString} {all.size} {gen}"
  for i in [:all.size] do
    orig.restore true
    let c := all[i]!
    let h ← IO.getNumHeartbeats
    let applicable ← boundedAction c.tactic
    let closed ← if applicable then allCertified roots else pure false
    let directCost := (← IO.getNumHeartbeats) - h
    let mut twoStep := false
    let mut nContinuation := 0
    if applicable && !closed && !(← getUnsolvedGoals).isEmpty then
      let child ← Tactic.saveState
      for j in [:bank.size] do
        child.restore true
        nContinuation := nContinuation + 1
        let ok ← boundedAction bank[j]!
        if ok && (← allCertified roots) then twoStep := true
    let cost := (← IO.getNumHeartbeats) - h
    IO.println s!"DOJO_ROW {id.getString} {i} {String.intercalate "," (c.fs.toList.map toString)} {applicable} {closed} {twoStep} {nContinuation} {cost} {directCost} {c.priority} {c.exactMatch} {(Json.str c.kind).compress} {(Json.str c.origin).compress} {(Json.str c.ty).compress} {(Json.str c.tactic).compress}"
  orig.restore true
end DojoReplay
