import TransportSeqInput
import Lean

open Lean Meta Elab Tactic

namespace TransportSeqSearch

private partial def signature (e : Expr) (arity : Nat := 0) : Option Name × Nat :=
  match e with
  | .forallE _ _ b _ => signature b (arity + 1)
  | _ => (e.getAppFn.constName?, arity)

private def inModule (env : Environment) (prefixes : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    match env.header.moduleNames[idx]? with
    | none => false
    | some modName => prefixes.any (fun p => p.isPrefixOf modName)

private def candidateType (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo _ => true
  | .opaqueInfo _ => true
  | _ => false

private def matchesType (name : Name) (wanted : Expr) : TacticM Bool := withMainContext do
  let saved ← Tactic.saveState
  let ok ← try
    let term ← mkConstWithFreshMVarLevels name
    isDefEq (← inferType term) wanted
  catch _ => pure false
  saved.restore true
  return ok

private def candidates (prefixes : Array Name) (wanted : Expr) (limit : Nat) : TacticM (Array Name) := do
  let env ← getEnv
  let key := signature wanted
  let mut result := #[]
  for (n, ci) in env.constants do
    if result.size ≥ limit then break
    if candidateType ci && inModule env prefixes n && signature ci.type == key then
      if ← matchesType n wanted then
        result := result.push n
  return result

private structure Candidate where
  label : String
  term : TSyntax `term

private def enumerate (direct endos : Array Name) (limit : Nat) : TacticM (Array Candidate) := do
  let mut result := #[]
  for n in direct do
    if result.size ≥ limit then break
    let id := mkIdent n
    let term ← `(term| @$id)
    result := result.push ⟨toString n, term⟩
  for n in direct do
    for m in endos do
      if result.size ≥ limit then break
      let a := mkIdent n
      let b := mkIdent m
      let term ← `(term| fun {α} xs => $b ($a xs))
      result := result.push ⟨s!"{m} ∘ {n}", term⟩
  return result

private def solve (prefixes : Array Name) (endoExpr : Syntax) (limit : Nat) (discharge : Syntax) : TacticM Unit := do
  let target ← withMainContext do whnf (← (← getMainGoal).getType)
  if !target.isAppOfArity ``Exists 2 then
    throwError "bridge_search requires an existential bridge contract"
  let wanted := target.getAppArgs[0]!
  let endo ← withMainContext do
    let t ← Term.elabTerm endoExpr none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let direct ← candidates prefixes wanted limit
  let endos ← candidates prefixes endo limit
  let list ← enumerate direct endos limit
  let start ← Tactic.saveState
  let mut winner : Option Tactic.SavedState := none
  let mut passed : Array String := #[]
  let mut unknown : Array String := #[]
  for cand in list do
    start.restore true
    let ok ← try
      withoutRecover do
        let t := cand.term
        evalTactic (← `(tactic| refine ⟨$t, ?_⟩))
        evalTactic discharge
        if !(← getUnsolvedGoals).isEmpty then
          throwError "bridge candidate has unresolved obligations"
      pure true
    catch _ => pure false
    if ok then
      passed := passed.push cand.label
      if winner.isNone then winner := some (← Tactic.saveState)
    else
      unknown := unknown.push cand.label
  let msg := s!"direct={direct.size}; endos={endos.size}; tested={list.size}; passed={passed.size}; unknown={unknown.size}; verified={String.intercalate "," passed.toList}; unresolved={String.intercalate "," unknown.toList}"
  match winner with
  | some saved =>
    saved.restore true
    logInfo m!"bridge_search success; {msg}"
  | none =>
    start.restore true
    throwError "bridge_search unknown; {msg}"

syntax (name := bridgeSearchTac) "bridge_search" "[" ident,* "]"
  "endo" "(" term ")" "limit" num "discharge" tactic : tactic

@[tactic bridgeSearchTac] def evalBridgeSearch : Tactic := fun stx =>
  match stx with
  | `(tactic| bridge_search [$mods:ident,*] endo ($endoArg:term) limit $cap:num discharge $dis:tactic) =>
    solve (mods.getElems.map (fun x => x.getId)) endoArg.raw cap.getNat dis.raw
  | _ => throwUnsupportedSyntax

open TransportSeqInput

set_option maxHeartbeats 5000000 in
theorem discoveredBridge : ∃ φ : ∀ {α : Type}, Array α → List α, Bridge arrayOps φ := by
  bridge_search [Init.Prelude, Init.Data.Array, Init.Data.List]
    endo (∀ {α : Type}, List α → List α) limit 32
    discharge (constructor <;> intros <;> simp [arrayOps])

theorem translated : Goal := by
  intro α β f hf a xs
  obtain ⟨φ, hφ⟩ := discoveredBridge
  exact transport arrayOps φ hφ hf a xs

run_cmd do
  let env ← getEnv
  for (declName, depName) in [(``translated, ``transport), (``translated, ``discoveredBridge),
      (``transport, ``List.mem_map_of_injective)] do
    let some info := env.find? declName | throwError "dependency audit: missing {declName}"
    let some value := info.value? (allowOpaque := true) | throwError "dependency audit: no value for {declName}"
    unless value.getUsedConstants.contains depName do
      throwError "dependency audit: {declName} does not explicitly depend on {depName}"
    logInfo m!"dependency audit: {declName} → {depName}"

#print axioms discoveredBridge
#print axioms translated

end TransportSeqSearch
