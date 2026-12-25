import StrictBenchmark
import StrictSearchAutoV3

universe u

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2000 in
theorem StrictBenchmark.discoveredV3 : StrictBenchmark.Goal.{u} := by
  strict_auto_v3 [Init, Mathlib.Logic, Mathlib.Data, Mathlib.Algebra.Group, Mathlib.SetTheory]
    terms [Init.Prelude, Init.Data.Prod, Init.Data.Sum, Mathlib.Algebra.Group.Defs, Mathlib.Data.Set.Defs]
    limit 24 depth 64 budget 5000

#print axioms StrictBenchmark.discoveredV3
