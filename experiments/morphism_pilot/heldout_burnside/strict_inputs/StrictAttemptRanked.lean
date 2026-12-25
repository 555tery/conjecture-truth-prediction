import StrictBenchmark
import StrictSearchRanked
import Lean.Util.CollectAxioms

open Lean Elab Command

universe u

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2000 in
theorem StrictBenchmark.discoveredRanked : StrictBenchmark.Goal.{u} := by
  strict_ranked [Init, Mathlib.Logic, Mathlib.Data, Mathlib.Algebra.Group, Mathlib.SetTheory]
    terms [Init.Prelude, Init.Data.Prod, Init.Data.Sum, Mathlib.Algebra.Group.Defs, Mathlib.Data.Set.Defs]
    limit 24 depth 64 budget 5000 policy "__POLICY__"

#print axioms StrictBenchmark.discoveredRanked

run_cmd do
  let env ← getEnv
  let name := `StrictBenchmark.discoveredRanked
  let axs ← collectAxioms name
  unless axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
    throwError "unexpected proof axioms: {axs}"
  let some (.thmInfo info) := env.find? name | throwError "missing discovered theorem"
  let project : Array Name := #[`BurnsideInput, `JespersInput, `StrictBenchmark]
  let external : Array Name := #[`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]
  let mut pending := info.value.getUsedConstants ++ info.type.getUsedConstants
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some idx := env.getModuleIdxFor? n | throwError "unexpected local certificate dependency: {n}"
    let some mod := env.header.moduleNames[idx]? | throwError "missing module for {n}"
    if project.contains mod then
      let some ci := env.find? n | throwError "missing project dependency {n}"
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? true then
        pending := pending ++ v.getUsedConstants
    else unless external.any (fun p => p.isPrefixOf mod) do
      throwError "forbidden certificate dependency: {n} from {mod}"
  logInfo m!"STRICT_CERT_AUDIT_OK axioms={axs}; checkedDependencies={visited.size}; direct={info.value.getUsedConstants}"

