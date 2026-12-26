# Local core Lean baseline result

A fresh local Lean 4.37.0 replay of the frozen 20-candidate cohort (SHA-256 `a29764615b86c88f17cc3295d6270612fba2b63f84a517a12f54556ec12a2565`) proved **97 / 200** independent obligations. 103 remained unknown; none timed out. Combined positive replay certified all 97 discovered theorem declarations plus source sanity; only standard Lean axioms were used. The corrupted Bool proof was rejected.

| Obligation | Verified out of 20 |
|---|---:|
| zero_independent | 0 |
| neg_independent | 0 |
| add_independent | 9 |
| left_identity | 16 |
| right_identity | 18 |
| left_inverse | 16 |
| right_inverse | 17 |
| associative | 8 |
| commutative | 9 |
| recovery | 4 |

**No candidate independently obtained all seven fixed-anchor group and subtraction-recovery laws**, let alone all ten with anchor independence. Candidate007 proved 6/7 fixed-anchor laws and 7/10 overall (lacking left identity, zero independence, and negation independence). This is a partial result. Generic logical closure of previously established laws may derive more results, but this was deliberately not part of this direct baseline.

Each obligation uses an independent Lean process with a 50,000 heartbeat budget and 10-second wall limit, four simultaneous workers. No aggregate wall-clock measurement was collected; the result does not imply a speed comparison. Detailed per-obligation outcomes and diagnostics are in [LOCAL_BASELINE_RESULT.json](LOCAL_BASELINE_RESULT.json). The local replay used the actual evaluator and Lean toolchain in a read-only workspace; CI reruns the normal file-writing entrypoint.

## Separate generic algebraic closure

The generic rule library was applied identically to all 20 candidates, after the raw baseline was frozen. It proves missing left/right identity or inverse by commutativity, zero independence via subtraction recovery and inverse, negation independence via recovery at the common zero, and addition independence via generic double-negation. Its eight theorems use no axioms. The rule engine does not inspect the source axiom or candidate syntax to choose a candidate-specific argument.

Actual fresh Lean replay adds **11** obligations, yielding **108 / 200**. Both candidate007 and candidate019 now verify **all ten** obligations, including all three independence laws and subtraction recovery, and each yields a checked `AbelianGroupPresentation` term. The combined replay audited **119 declarations** (98 baseline including source sanity, eight generic lemmas, eleven derived laws, and two model definitions). Details: [LOCAL_CLOSURE_RESULT.json](LOCAL_CLOSURE_RESULT.json).

This is complete interpretation synthesis for two candidates under the fixed experiment. It does not show speed improvement over another theorem prover, and the closure phase must be compared separately from the original independent-tactic baseline. No aggregate wall-clock time was measured.
