import Lean

open Lean Meta Elab Tactic

namespace StrictSearchAuto

inductive Step where
  | introduce
  | assume
  | reflexivity
  | localApply (e : Expr)
  | globalApply (n : Name)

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
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let action := Step.localApply decl.toExpr
      if headConst (signature decl.type).1 == key then
        nearLocal := nearLocal.push action
      else
        otherLocal := otherLocal.push action
  let mut typeTerms : Array Step := #[]
  if let .sort _ := target then
    typeTerms := #[.globalApply ``Unit, .globalApply ``PUnit,
      .globalApply ``Prod, .globalApply ``Sum]
  let mut globals := select index target limit
  if headConst original != key then
    for name in select index original limit do
      if !globals.contains name && globals.size < limit then
        globals := globals.push name
  return first ++ nearLocal ++ typeTerms ++ globals.map Step.globalApply ++ otherLocal

private def perform : Step → TacticM Unit
  | .introduce => liftMetaTactic fun g => do
      let (_, next) ← g.intro1P
      pure [next]
  | .assume => liftMetaFinishingTactic fun g => g.assumption
  | .reflexivity => liftMetaFinishingTactic fun g => g.refl
  | .localApply e => liftMetaTactic fun g => g.apply e {newGoals := .all}
  | .globalApply n => liftMetaTactic fun g => g.applyConst n {newGoals := .all}

private partial def dfs (index : Index) (limit depth fuel : Nat) :
    TacticM (Bool × Nat) := do
  if (← getUnsolvedGoals).isEmpty then
    return (true, fuel)
  if depth == 0 || fuel == 0 then
    return (false, fuel)
  let steps ← available index limit
  let mut remaining := fuel
  for step in steps do
    if remaining == 0 then
      return (false, 0)
    remaining := remaining - 1
    let snapshot ← Tactic.saveState
    let advanced ← try
      perform step
      pure true
    catch _ => pure false
    if advanced then
      let (solved, left) ← dfs index limit (depth - 1) remaining
      remaining := left
      if solved then return (true, remaining)
    snapshot.restore true
  return (false, remaining)

def solve (modulePrefixes : Array Name) (limit depth budget : Nat) : TacticM Unit := do
  let index ← makeIndex modulePrefixes
  let snapshot ← Tactic.saveState
  let (solved, left) ← withoutRecover (dfs index limit depth budget)
  if solved then
    logInfo m!"strict_auto: success; indexed={index.size}; attempts={budget - left}"
  else
    snapshot.restore true
    throwError "strict_auto: unknown; indexed={index.size}; attempts={budget - left}"

syntax (name := strictAutoTac) "strict_auto" "[" ident,* "]"
  "limit" num "depth" num "budget" num : tactic

@[tactic strictAutoTac] def evalStrictAuto : Tactic := fun stx =>
  match stx with
  | `(tactic| strict_auto [$mods:ident,*] limit $l:num depth $d:num budget $b:num) => do
    let prefixes := mods.getElems.map (fun id => id.getId)
    solve prefixes l.getNat d.getNat b.getNat
  | _ => throwUnsupportedSyntax

set_option maxHeartbeats 2000000 in
theorem demoAutoEquality {α : Type} (a b : α) (h : a = b) : b = a := by
  strict_auto [Init.Prelude] limit 128 depth 8 budget 2000

theorem demoUnitWitness : ∃ T : Type, Nonempty T := by
  strict_auto [] limit 0 depth 8 budget 300

theorem demoProductWitness : ∃ T : Type, T = (Unit × Unit) := by
  strict_auto [] limit 0 depth 6 budget 1000

theorem demoSumWitness : ∃ T : Type, T = Sum Unit Unit := by
  strict_auto [] limit 0 depth 6 budget 1500

theorem demoFunctionWitness {α β : Type} (f : α → β) (a : α) : ∃ b, b = f a := by
  strict_auto [] limit 0 depth 8 budget 400

theorem demoBacktrack (P Q : Prop) (q : Q) : P ∨ Q := by
  strict_auto [] limit 0 depth 6 budget 200

theorem demoUnknown (P : Prop) : P → P := by
  fail_if_success strict_auto [] limit 0 depth 0 budget 0
  intro hp
  exact hp

end StrictSearchAuto

#print axioms StrictSearchAuto.demoAutoEquality
#print axioms StrictSearchAuto.demoUnitWitness
#print axioms StrictSearchAuto.demoProductWitness
#print axioms StrictSearchAuto.demoSumWitness
#print axioms StrictSearchAuto.demoFunctionWitness
#print axioms StrictSearchAuto.demoBacktrack
#print axioms StrictSearchAuto.demoUnknown
