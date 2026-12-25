import Mathlib.Data.Nat.Basic
import ChronologicalProofTrace

set_option maxHeartbeats 5000000
set_option maxRecDepth 2000

#trace_statement "smoke" "neutral" "fresh-statement-parser" TraceSmoke.AbsentTarget
  (∀ n : Nat, 0 + n = n) limit 24 cap 20000

def FreshPolymorphicGoal : Prop := ∀ (α : Type*) (x : α), x = x

#trace_definition "smoke" "neutral" "fresh-universe-parameters" TraceSmoke.AbsentPoly FreshPolymorphicGoal limit 12 cap 20000
