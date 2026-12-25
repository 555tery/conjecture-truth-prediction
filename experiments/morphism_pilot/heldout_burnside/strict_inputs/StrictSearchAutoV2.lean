import Lean

open Lean Meta Elab Tactic

namespace StrictSearchAutoV2

inductive Step where
  | introduce
  | assume
  | reflexivity
  | localApply (e : Expr)
  | globalApply (n : Name)
  | localCases (f : FVarId)

structure Entry where
  name : Name
  symbols : Array Name
  arity : Nat
  ordinal : Nat

structure Index where
  byHead : Std.HashMap Name (Array Entry) := {}
  wildcard : Array Entry := #[]
  size : Nat := 0

private def headConst (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | _ => none

private partial def signature (e : Expr) (arity : Nat := 0) : Expr × Nat :=
  match e with
  | .forallE _ _ b _ => signature b (arity + 1)
  | _ => (e, arity)

private def inModule (env : Environment) (prefixes : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    match env.header.moduleNames[idx]? with
    | none => false
    | some modName => prefixes.any (fun p => p.isPrefixOf modName)

def makeIndex (prefixes : Array Name) : CoreM Index := do
  if prefixes.isEmpty then return {}
  let env ← getEnv
  let mut index : Index := {}
  for (name, info) in env.constants do
    if !inModule env prefixes name then continue
    match info with
    | .thmInfo thm =>
      let (body, arity) := signature thm.type
      let entry : Entry := ⟨name, body.getUsedConstants, arity, index.size⟩
      index := match headConst body with
      | some head =>
        let bucket := (index.byHead.get? head).getD #[]
        { index with byHead := index.byHead.insert head (bucket.push entry), size := index.size + 1 }
      | none => {index with wildcard := index.wildcard.push entry, size := index.size + 1}
    | _ => pure ()
  return index

private structure Ranked where
  entry : Entry
  overlap : Nat
  sameHead : Bool

private def rankLe (a b : Ranked) : Bool :=
  if a.sameHead != b.sameHead then a.sameHead
  else if a.overlap != b.overlap then decide (a.overlap > b.overlap)
  else if a.entry.arity != b.entry.arity then decide (a.entry.arity < b.entry.arity)
  else decide (a.entry.ordinal < b.entry.ordinal)

private def select (index : Index) (target : Expr) (limit : Nat) : Array Name := Id.run do
  if limit == 0 then return #[]
  let symbols := target.getUsedConstants
  let bucket := match headConst target with
    | some k => (index.byHead.get? k).getD #[]
    | none => #[]
  let rank (e : Entry) (sameHead : Bool) : Ranked :=
    ⟨e, e.symbols.foldl (fun c n => if symbols.contains n then c + 1 else c) 0, sameHead⟩
  let scored : Array Ranked := bucket.map (fun e => rank e true) ++
    index.wildcard.map (fun e => rank e false)
  let ordered := scored.qsort rankLe
  return (ordered.extract 0 (min limit ordered.size)).map (fun r => r.entry.name)

private def localProjections (e : Expr) : MetaM (Array Expr) := do
  let type ← whnf (← inferType e)
  let some name := headConst type | return #[]
  let some info := getStructureInfo? (← getEnv) name | return #[]
  let mut result := #[]
  for i in [:min info.fieldNames.size 24] do
    let field := Expr.proj name i e
    try
      let _ ← inferType field
      result := result.push field
    catch _ => pure ()
  return result

private def available (index : Index) (limit : Nat) : TacticM (Array Step) := withMainContext do
  let goal ← getMainGoal
  let original ← instantiateMVars (← goal.getType)
  let target ← whnf original
  let key := headConst target
  let mut first : Array Step := #[.assume, .reflexivity]
  if let .forallE _ _ _ _ := target then
    first := first.push .introduce
  if let some n := key then
    if let some (.inductInfo info) := (← getEnv).find? n then
      for ctor in info.ctors do
        first := first.push (.globalApply ctor)
  let mut nearLocal : Array Step := #[]
  let mut otherLocal : Array Step := #[]
  let mut eliminations : Array Step := #[]
  let mut projected : Array Expr := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let action := Step.localApply decl.toExpr
      if headConst (signature decl.type).1 == key then
        nearLocal := nearLocal.push action
      else
        otherLocal := otherLocal.push action
      if projected.size < 48 then
        projected := projected ++ (← localProjections decl.toExpr)
      if eliminations.size < 8 && (← isProp decl.type) then
        if let some n := headConst (← whnf decl.type) then
          if let some (.inductInfo info) := (← getEnv).find? n then
            if info.numIndices == 0 && info.ctors.length ≤ 2 then
              eliminations := eliminations.push (.localCases decl.fvarId)
  let direct := projected.extract 0 (min projected.size 48)
  for field in direct do
    if projected.size < 64 then
      projected := projected ++ (← localProjections field)
  for field in projected.extract 0 (min projected.size 64) do
    let type ← inferType field
    if headConst (signature type).1 == key then
      nearLocal := nearLocal.push (.localApply field)
    else
      otherLocal := otherLocal.push (.localApply field)
  let mut typeTerms : Array Step := #[]
  if let .sort level := target then
    if level == .zero then
      typeTerms := #[.globalApply ``True, .globalApply ``False]
    else
      typeTerms := #[.globalApply ``Unit, .globalApply ``PUnit,
        .globalApply ``Prod, .globalApply ``Sum, .globalApply ``Subtype]
  let mut globals := select index target limit
  if headConst original != key then
    for name in select index original limit do
      if !globals.contains name && globals.size < limit then
        globals := globals.push name
  return first ++ nearLocal ++ eliminations ++ typeTerms ++ globals.map Step.globalApply ++ otherLocal

private def perform : Step → TacticM Unit
  | .introduce => liftMetaTactic fun g => do
      let (_, next) ← g.intro1P
      pure [next]
  | .assume => liftMetaFinishingTactic fun g => g.assumption
  | .reflexivity => liftMetaFinishingTactic fun g => g.refl
  | .localApply e => liftMetaTactic fun g => g.apply e {newGoals := .all}
  | .globalApply n => liftMetaTactic fun g => g.applyConst n {newGoals := .all}
  | .localCases f => liftMetaTactic fun g => do
      return (← g.cases f).toList.map (·.mvarId)

private def stepKind : Step → String
  | .introduce => "intro"
  | .assume => "assume"
  | .reflexivity => "refl"
  | .localApply _ => "local"
  | .globalApply _ => "global"
  | .localCases _ => "cases"

private def headLabel (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => toString n
  | .forallE .. => "forall"
  | .sort _ => "sort"
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .proj .. => "projection"
  | _ => "other"

private def goalLabel : TacticM String := withMainContext do
  let original ← instantiateMVars (← (← getMainGoal).getType)
  let raw := headLabel original
  let reduced := headLabel (← whnf original)
  return if raw == reduced then raw else raw ++ "→" ++ reduced

private def bump (counts : List (String × Nat)) (key : String) : List (String × Nat) :=
  if counts.any (fun item => item.1 == key) then
    counts.map (fun item => if item.1 == key then (key, item.2 + 1) else item)
  else
    counts ++ [(key, 1)]

private structure Stats where
  nodes : Nat := 0
  maxDepth : Nat := 0
  tacticFailures : Nat := 0
  advances : Nat := 0
  backtracks : Nat := 0
  depthStops : Nat := 0
  headOverflow : Nat := 0
  heads : List (String × Nat) := []
  firstHeads : Array String := #[]
  stepCounts : List (String × Nat) := []

private def recordNode (s : Stats) (label : String) (pathDepth : Nat) : Stats :=
  let known := s.heads.any (fun pair => pair.1 == label)
  { s with
    nodes := s.nodes + 1
    maxDepth := max s.maxDepth pathDepth
    heads := if known || s.heads.length < 48 then bump s.heads label else s.heads
    headOverflow := s.headOverflow + if known || s.heads.length < 48 then 0 else 1
    firstHeads := if s.firstHeads.size < 40 then s.firstHeads.push label else s.firstHeads }

private def countText (counts : List (String × Nat)) : String :=
  String.intercalate "," (counts.map fun pair => s!"{pair.1}:{pair.2}")

private def Stats.render (s : Stats) : String :=
  s!"nodes={s.nodes}; maxDepth={s.maxDepth}; advances={s.advances}; tacticFailures={s.tacticFailures}; backtracks={s.backtracks}; depthStops={s.depthStops}; heads={countText s.heads}; headOverflow={s.headOverflow}; steps={countText s.stepCounts}; firstHeads={String.intercalate "," s.firstHeads.toList}"

private partial def dfs (index : Index) (limit depth fuel pathDepth : Nat) (stats : Stats) :
    TacticM (Bool × Nat × Stats) := do
  if (← getUnsolvedGoals).isEmpty then
    return (true, fuel, stats)
  let label ← goalLabel
  let mut stats := recordNode stats label pathDepth
  if depth == 0 then
    return (false, fuel, {stats with depthStops := stats.depthStops + 1})
  if fuel == 0 then
    return (false, fuel, stats)
  let steps ← available index limit
  let mut remaining := fuel
  for step in steps do
    if remaining == 0 then
      return (false, 0, stats)
    remaining := remaining - 1
    stats := {stats with stepCounts := bump stats.stepCounts (stepKind step)}
    let snapshot ← Tactic.saveState
    let advanced ← try
      perform step
      pure true
    catch _ => pure false
    if advanced then
      stats := {stats with advances := stats.advances + 1}
      let (solved, left, nextStats) ← dfs index limit (depth - 1) remaining (pathDepth+1) stats
      remaining := left
      stats := nextStats
      if solved then return (true, remaining, stats)
      stats := {stats with backtracks := stats.backtracks + 1}
    else
      stats := {stats with tacticFailures := stats.tacticFailures + 1}
    snapshot.restore true
  return (false, remaining, stats)

def solve (modulePrefixes : Array Name) (limit depth budget : Nat) : TacticM Unit := do
  let index ← makeIndex modulePrefixes
  let snapshot ← Tactic.saveState
  let (solved, left, stats) ← withoutRecover (dfs index limit depth budget 0 {})
  if solved then
    logInfo m!"strict_auto_v2: success; indexed={index.size}; attempts={budget - left}; {stats.render}"
  else
    snapshot.restore true
    throwError "strict_auto_v2: unknown; indexed={index.size}; attempts={budget - left}; {stats.render}"

syntax (name := strictAutoV2Tac) "strict_auto_v2" "[" ident,* "]"
  "limit" num "depth" num "budget" num : tactic

@[tactic strictAutoV2Tac] def evalStrictAutoV2 : Tactic := fun stx =>
  match stx with
  | `(tactic| strict_auto_v2 [$mods:ident,*] limit $l:num depth $d:num budget $b:num) => do
    let prefixes := mods.getElems.map (fun id => id.getId)
    solve prefixes l.getNat d.getNat b.getNat
  | _ => throwUnsupportedSyntax

set_option maxHeartbeats 2000000 in
theorem demoAutoEquality {α : Type} (a b : α) (h : a = b) : b = a := by
  strict_auto_v2 [Init.Prelude] limit 128 depth 8 budget 2000

theorem demoUnitWitness : ∃ T : Type, Nonempty T := by
  strict_auto_v2 [] limit 0 depth 8 budget 300

theorem demoProductWitness : ∃ T : Type, T = (Unit × Unit) := by
  strict_auto_v2 [] limit 0 depth 6 budget 1000

theorem demoSumWitness : ∃ T : Type, T = Sum Unit Unit := by
  strict_auto_v2 [] limit 0 depth 6 budget 1500

theorem demoFunctionWitness {α β : Type} (f : α → β) (a : α) : ∃ b, b = f a := by
  strict_auto_v2 [] limit 0 depth 8 budget 400

theorem demoBacktrack (P Q : Prop) (q : Q) : P ∨ Q := by
  strict_auto_v2 [] limit 0 depth 6 budget 200

structure Box (α : Type) where
  elem : α

theorem demoProjection (α : Type) (b : Box α) : α := by
  strict_auto_v2 [] limit 0 depth 6 budget 300

theorem demoCases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  strict_auto_v2 [] limit 0 depth 8 budget 800

theorem demoDependentSubtype (α : Type) (a : α) : ∃ t : {x : α // x = a}, t.val = a := by
  strict_auto_v2 [] limit 0 depth 10 budget 1000

theorem demoDependentSum : ∃ s : Sum Unit Unit, ∃ t : {x : Sum Unit Unit // x = s}, t.val = s := by
  strict_auto_v2 [] limit 0 depth 14 budget 1500

theorem demoUnknown (P : Prop) : P → P := by
  fail_if_success strict_auto_v2 [] limit 0 depth 0 budget 0
  intro hp
  exact hp

end StrictSearchAutoV2

#print axioms StrictSearchAutoV2.demoAutoEquality
#print axioms StrictSearchAutoV2.demoUnitWitness
#print axioms StrictSearchAutoV2.demoProductWitness
#print axioms StrictSearchAutoV2.demoSumWitness
#print axioms StrictSearchAutoV2.demoFunctionWitness
#print axioms StrictSearchAutoV2.demoBacktrack
#print axioms StrictSearchAutoV2.demoProjection
#print axioms StrictSearchAutoV2.demoCases
#print axioms StrictSearchAutoV2.demoDependentSubtype
#print axioms StrictSearchAutoV2.demoDependentSum
#print axioms StrictSearchAutoV2.demoUnknown
