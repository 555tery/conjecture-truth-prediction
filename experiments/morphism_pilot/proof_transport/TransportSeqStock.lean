import TransportSeqInput
import Mathlib.Tactic

namespace TransportSeqStock

set_option maxHeartbeats 5000000 in
theorem translated : TransportSeqInput.Goal := by
  intro α β f hf a xs
  first
  | exact?
  | (simp_all; done)
  | (aesop; done)
  | (grind; done)

#print axioms translated

end TransportSeqStock
