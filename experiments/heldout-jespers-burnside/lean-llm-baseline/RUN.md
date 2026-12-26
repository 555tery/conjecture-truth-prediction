# Baseline run manifest

- Track: ordinary agent-assisted discovery, independent of automated generator.
- Frozen candidate: b815e3cb0d94236c763fe2b8cc152308562d5a72, PROOF.md.
- Lean candidate: Baseline.lean (initial 513b5324ba1a41ac6e940e64f37c28e33a97600e; revised c77b19b0d3e3d27ffec3bc241d2da21437d8c86f).
- Inputs: positive n, arbitrary finitely expressed group word w, finite-group universal word law for groups of exponent dividing n, explicit group counterexample and valuation. The source assumptions are explicit theorem parameters, not added axioms.
- Discovery method: ordinary reasoning from definition of rack and group action; no existing bridge theorem or solver.
- Mathematical candidate: full conditional separation.
- E prover: unavailable in checked cloud shell PATH; not executed. No E proof claimed.
- Kernel verification: Lean 4.37.0 exists in shared toolchain; no Mathlib available there, so use experiment CI pinned Mathlib project. Pending diagnostics.
- Command: `lake env lean experiments/heldout-jespers-burnside/lean-llm-baseline/Baseline.lean` from a configured Mathlib project (or absolute file path).
- Entry points: `BlindBaseline.conditionalTransfer`, `BlindBaseline.braid`, `BlindBaseline.component_inverse`, `BlindBaseline.finiteTransfer`, `BlindBaseline.witnessClass`, `BlindBaseline.witnessFailure`.
- Axiom displays for conditionalTransfer and braid at the end of the file; acceptance requires compilation with no sorryAx or unknown axioms.
