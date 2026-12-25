# Real Mathlib theory-interpretation pilot

This step replaces the purely synthetic group-word benchmark with genuine Mathlib declarations and kernel obligations. It is **not yet a general graph neural model or a confirmed speedup**. Lean and Mathlib are pinned in the parent Lake project.

## Components

- `ExtractGraph.lean`: exports elaborated declaration types as an anonymous structural DAG, with ordered expression edges, binder info, universe shape, and references to other declarations to a bounded depth. Names/string literals live in a separate metadata file. No proof terms are included. Numeric IDs are local to an extraction; models must be permutation invariant. This is a type-expression structural representation, not per-node inferred typing or a proof graph.
- `kernel-check.mjs`: independent bounded Lean process checks candidate definitions and theorem-transport certificates, audits transitive axioms, and saves successful replay files. Proof failures/timeouts are unknown, not mathematical negatives. Process times include import/startup, which must not be mistaken for the cost of an in-process Lean tactic.
- `torsor_cases.mjs`: 4 group-word actions, 16 paired torsor candidates. Fixed target carrier group G, native multiplication and unit, explicitly limited candidate grammar. Actual Mathlib `MulAction` and `Torsor` instances are reconstructed and `inv_smul_smul` / `sdiv_mul_sdiv_cancel` are invoked with the recovered instance. Exact free-group normalization gives 3 and 2 admissible candidates respectively. The verifier checks direct source-theorem and bridge usage in the proof term; this is not a full dependency/nonvacuity audit.
- `lattice_cases.mjs`: 7 development cases, 44 candidate maps using Bool, set inclusion, divisibility on naturals, and Boolean rings over sets. Construct explicit Mathlib structures and transport `inf_left_comm`, `sup_left_comm` and `BooleanRing.mul_one_add_self`. Candidate proof scripts use known primitive laws; failures remain unknown. These are not 7 independent mathematical families. Pool Boolean/set cases in related families in any future split; none of these cases is advertised as a fresh blind test after development.
- `gold/SchreierBridge.lean`: separately stored reference proof candidate relating directed reachability in a monoid-labeled Schreier quiver and orbit under the generated submonoid, with pretransitivity corollary. The pinned existing Mathlib theorem concerns a group action and symmetrified reachability. This candidate proof uses path induction and submonoid closure induction, not that existing theorem. Hide this file, its aliases and source notes from future model input. This is a gold replay/verification target, not automatic discovery.

## Experiment

```sh
cd experiments/morphism_pilot
lake exe cache get
lake env lean --run real_mathlib/ExtractGraph.lean /tmp/graph.json /tmp/graph-metadata.json 1 Mathlib.Algebra.Torsor.Defs MulAction Torsor
node real_mathlib/run.mjs /tmp/mathlib-morphism-report
lake env lean real_mathlib/gold/SchreierBridge.lean
```

The run first checks an independent trivial proof, then label-checks all bounded action/torsor candidates and compares first-certificate elapsed time for plain, exponent-profile, frozen prior neural and exact free-word-filter ordering. The frozen model is retrained **only** on the previous synthetic train split with seed 17 and same 127-feature MLP, not on the new group-action/torsor labels. It ranks complete candidate maps using structural features. This extension does not yet consume extracted Lean DAGs; those exports prepare the graph-model stage. Because the explicit finite candidate list puts familiar terms early, these two cases are demonstration tests, not a statistically meaningful benchmark. Exact filter is an essential non-straw comparator. A/B attempts are sequential and include ranking, checker process startup, proof checking and audit. Lattice certificates are collected separately with two workers; their per-attempt elapsed times are diagnostics, not an A/B comparison.

The CI checks graph extraction, candidate verification and the gold proof as separately observable steps, and uploads the generated artifacts. The first run failed on definition unfolding and one parser issue. Following the repairs, [CI 51745031839](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51745031839) passed all steps. Twelve candidate maps have audited Lean certificates, the two Schreier theorems compile, and both anonymous type graphs were exported. [Machine-readable summary](../results/real_mathlib_2026-12-25.json) records the actual A/B timings; action first certificate took one attempt for each method, torsor took five neural attempts vs one deterministic attempt. No speedup was established. Code outside this folder is not asked to learn from the new gold proofs.

Future experiments should use a fresh family-disjoint multi-theory dataset with graph-encoded candidate dependencies and cheap strong symbolic prefilters; compare actual goals closed under equal wall-clock budgets and audit complete proof dependencies. No training from failed proofs as false.
