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
      withoutRecover <| evalTactic stx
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


def withinBudget (remaining : Nat) (x : TacticM Bool) : TacticM Bool :=
  Core.withCurrHeartbeats <| monadMap (m := CoreM)
    (withReader fun ctx => { ctx with maxHeartbeats := remaining }) x

def stock (roots : List MVarId) (count : IO.Ref Nat) : TacticM (Bool × Nat) := do
  let origin ← Tactic.saveState
  let mut attempts := 0
  for a in bank do
    Core.checkMaxHeartbeats "stock"
    origin.restore
    attempts := attempts + 1
    count.set attempts
    if ← tryAction a then
      if ← allCertified roots then return (true, attempts)
      if !(← getUnsolvedGoals).isEmpty then
        let child ← Tactic.saveState
        for b in bank do
          child.restore
          attempts := attempts + 1
          count.set attempts
          if (← tryAction b) && (← allCertified roots) then return (true, attempts)
  origin.restore
  return (false, attempts)

def prepareIndex (roots : List MVarId) : TacticM Unit := do
  let initial ← Tactic.saveState
  for g in roots do
    initial.restore
    g.withContext do
      discard <| Lean.Meta.LibrarySearch.librarySearchSymm Lean.Meta.LibrarySearch.libSearchFindDecls g
    initial.restore
    let (_,g') ← g.intros
    g'.withContext do
      discard <| Lean.Meta.LibrarySearch.librarySearchSymm Lean.Meta.LibrarySearch.libSearchFindDecls g'
  initial.restore

def exactSearch (roots : List MVarId) : TacticM Bool := do
  for _ in [:roots.length] do
    Core.checkMaxHeartbeats "exactSearch"
    if (← getUnsolvedGoals).isEmpty then break
    unless ← tryAction "exact?" do return false
  allCertified roots

def indexedSearch (roots : List MVarId) (count found : IO.Ref Nat) : TacticM (Bool × Nat × Nat) := do
  let goal ← getMainGoal
  let origin ← Tactic.saveState
  let candidates ← goal.withContext do
    Lean.Meta.LibrarySearch.libSearchFindDecls (← goal.getType)
  found.set candidates.size
  let mut tried := 0
  for cand in candidates do
    Core.checkMaxHeartbeats "indexed"
    if tried >= 32 then break
    origin.restore
    tried := tried + 1
    count.set tried
    try
      goal.withContext do
        let term ← Lean.Meta.LibrarySearch.mkLibrarySearchLemma cand.1 cand.2
        let rest ← goal.apply term
        let old ← getUnsolvedGoals
        setGoals (rest ++ old.filter (· != goal))
      if ← allCertified roots then return (true, tried, candidates.size)
      if !(← getUnsolvedGoals).isEmpty then
        if (← tryAction "solve_by_elim") && (← allCertified roots) then
          return (true, tried, candidates.size)
    catch _ => pure ()
  origin.restore
  return (false, tried, candidates.size)

elab "dojo_probe " id:str : tactic => do
  let roots ← getUnsolvedGoals
  if roots.isEmpty then return
  let orig ← Tactic.saveState
  let mut printed : List String := []
  for g in roots do
    printed := printed ++ [toString (← ppGoal g)]
  IO.println s!"DOJO_STATE {id.getString} {(Json.str (String.intercalate "\n\n" printed)).compress}"
  let prepH ← IO.getNumHeartbeats
  let prepT ← IO.monoMsNow
  let prepOk ← try
    prepareIndex roots
    pure true
    catch _ => pure false
  orig.restore
  IO.println s!"DOJO_PREP {id.getString} {prepOk} {(← IO.getNumHeartbeats) - prepH} {(← IO.monoMsNow) - prepT}"
  for m in [0,1,2] do
    orig.restore
    let h ← IO.getNumHeartbeats
    let t ← IO.monoMsNow
    let count ← IO.mkRef (0 : Nat)
    let found ← IO.mkRef (0 : Nat)
    let timeout ← IO.mkRef false
    let ok ← try
      withinBudget 50000000 do
        if m == 0 then
          let (r,n) ← stock roots count
          count.set n
          return r
        else if m == 1 then
          count.set roots.length
          exactSearch roots
        else
          let (r,n,k) ← indexedSearch roots count found
          count.set n
          found.set k
          return r
      catch ex =>
        timeout.set ex.isMaxHeartbeat
        pure false
    let cost := (← IO.getNumHeartbeats) - h
    if cost > 50000000 then timeout.set true
    let elapsed := (← IO.monoMsNow) - t
    IO.println s!"DOJO_INDEX {id.getString} {m} {ok && cost <= 50000000} {← count.get} {← found.get} {cost} {elapsed} {← timeout.get}"
  orig.restore
end DojoReplay
