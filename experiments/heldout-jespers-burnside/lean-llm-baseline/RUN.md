# Baseline run manifest

- Track: ordinary agent-assisted discovery, independent of automated generator.
- Frozen candidate: b815e3cb0d94236c763fe2b8cc152308562d5a72, PROOF.md.
- Kernel-verified source: Baseline.lean at 0d2b7544df8c6de3805df0113348b8747c10fc42.
- Inputs: positive n, arbitrary finitely expressed group word w, finite-group universal word law for groups of exponent dividing n, explicit group counterexample and valuation. The source assumptions are explicit theorem parameters, not added axioms.
- Discovery method: ordinary reasoning from definition of rack and group action; no existing bridge theorem or solver.
- Mathematical candidate: full conditional separation. EquationSchema is fixed syntax over Nat variable labels; class_iff_schema proves equivalence with the signed-product formulation. Component inverses, bijectivity and braid are checked independently.
- E prover: unavailable in checked cloud shell PATH; not executed. No E proof claimed.
- Kernel verification: PASS, Lean 4.37.0, pinned Mathlib b19a33d, UTC 20:38 on 2026-12-26. Imports Mathlib.GroupTheory.Perm.Finite and Mathlib.Tactic.Group.
- Command: `lake env lean /absolute/path/to/Baseline.lean` from the pinned Mathlib project.
- Exit code 0; nonfatal style/unused-tactic warnings only.
- Entry points: `BlindBaseline.conditionalTransfer`, `BlindBaseline.braid`, `BlindBaseline.component_inverse`, `BlindBaseline.finiteTransfer`, `BlindBaseline.witnessClass`, `BlindBaseline.witnessFailure`, `BlindBaseline.class_iff_schema`.
- Axiom output:

```
'BlindBaseline.conditionalTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlindBaseline.braid' depends on axioms: [propext, Quot.sound]
```

No sorryAx, no unknown axioms, and no unconditional Burnside premise asserted. This is an agent-produced baseline certificate, not automated generator discovery.
