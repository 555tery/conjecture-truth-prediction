import StrictBenchmark
import StrictSearchPreview

universe u

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2000 in
theorem StrictBenchmark.discoveredPreview : StrictBenchmark.Goal.{u} := by
  strict_preview [Init, Mathlib.Logic, Mathlib.Data, Mathlib.Algebra.Group, Mathlib.SetTheory]
    terms [Init.Prelude, Init.Data.Prod, Init.Data.Sum, Mathlib.Algebra.Group.Defs, Mathlib.Data.Set.Defs]
    limit 24 depth 64 budget 5000 width 1

#print axioms StrictBenchmark.discoveredPreview
