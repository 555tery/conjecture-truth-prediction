import StrictBenchmark
import StrictSearchAuto
universe u
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2000 in
theorem StrictBenchmark.discovered : StrictBenchmark.Goal.{u} := by
  strict_auto [Init, Mathlib.Logic, Mathlib.Data, Mathlib.Algebra.Group, Mathlib.SetTheory] limit 24 depth 64 budget 5000
#print axioms StrictBenchmark.discovered
