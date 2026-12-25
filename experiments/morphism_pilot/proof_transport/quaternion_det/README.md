# Symbolic four-square identity via complex matrix determinant

Inputs: Source.lean/source.json (Mathlib 2×2 complex matrices, named Matrix.det_mul theorem), Target.lean/target.json (independent four-dimensional bilinear product and squared norm). There is no source-to-target map in either input.

The grammar uses a complex linear form in each of four matrix entries: its real and imaginary parts are signed target coordinates with distinct indices. The 48 options per entry form 5,308,416 possible maps. Requiring a unital representation is a sound constraint for the declared grammar challenge, leaving 20,736. Exact integer coefficient comparison of quadratic determinant identities leaves 48; exact bilinear matrix multiplication identities over basis pairs identify 24 preserving maps. The 24 other determinant-compatible maps have explicit multiplication counterexamples; these refutations are about the candidate representations in the declared algebra-homomorphism grammar, never false labels for the target norm law. A separate complete separating-evaluation audit confirms the exact same candidate sets.

Every positive Lean certificate proves universal polynomial matrix multiplication and determinant/norm identities over arbitrary real inputs, then invokes Matrix.det_mul explicitly. Every negative certificate refutes universal multiplication preservation using one concrete basis mismatch; determinant compatibility is also verified symbolically. A direct Lean stock baseline proves the target norm law using simp and ring. This is an honest baseline; no claim that transfer will beat it. The benchmark is intentionally constructed, not claimed research novelty; it tests symbolic proof checking, unlike finite table feasibility.

From a Lean project pinned to mathlib revision b19a33db3379b26e9dd8e640ee93c4f0548fca0a:

```sh
node /path/to/quaternion-det-port/solve.mjs /tmp/quaternion-det
lake env lean /tmp/quaternion-det/certificates/Positive01.lean
lake env lean /tmp/quaternion-det/certificates/Negative01.lean
lake env lean /tmp/quaternion-det/StockBaseline.lean
node /path/to/quaternion-det-port/verify.mjs /tmp/quaternion-det
```

The last step checks all 49 independent declarations/files with per-file elapsed times, axiom checks, and retained logs; a compiler failure/timeout is UNKNOWN and causes a nonzero run result, not a negative mathematical label. It is intentionally more expensive than the exact prefilter. Do not feed generated certificate files, report.json, or verification logs to a model; source and target definitions and the declared grammar are inputs, while expanded candidates and their labels are evaluator-only. Lean compilation remains pending.

**Important alternative interpretation:** every one of the 24 strict non-homomorphisms is a genuine anti-homomorphism, independently verified over all bilinear basis pairs. Those files additionally contain universal reversed multiplication certificates and a transport of the same target norm law via determinant multiplicativity in reversed order and commutativity of scalar multiplication. Thus there are 24 strict homomorphism positives and 24 strict homomorphism negatives, but all 48 candidates are positive for the broader task "find a representation that transports this theorem" when opposite multiplication is admitted. Do not mix these label semantics.
