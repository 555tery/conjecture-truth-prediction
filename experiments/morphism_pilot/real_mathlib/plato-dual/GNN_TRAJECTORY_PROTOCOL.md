# Learned proof-state trajectory geometry — pilot protocol

User direction (2026-12-25): first evaluate a learned graph encoder on Lean AST/proof-state graphs, without Koopman operators. Regard a proof as a sequence of typed Lean states, not solely its theorem statement or final proof term. Encode each state with the same permutation-invariant graph encoder; compare held-out paired trajectories and their step displacement vectors with simple geometric transformations.

Inputs: elaborated typed syntax, binder scope, local hypotheses and all active goals; no theorem names, target proof bodies, theorem identifiers, split membership or gold path annotations in model features. Terminal zero-goal states are explicit. Dependency features must be available before the step; action metadata is separate (not a target identifier). Record actual successful Lean steps with exact before/after states and retain source/evaluator identity only for split and paired evaluation. Use existing graph schema and encoder where possible.

Experiments:
1. Small real paired OrderDual proof-step graph export, reusing verified prescribed transitions in CI 51786485275. Smoke test only; the four families have already been inspected and must not be claimed as a blind generalization.
2. Expand to independently selected Mathlib modules/families and actual tactic traces, freeze splits and deduplicate before training. Keep Jespers/Burnside target and all evaluator-only traces excluded.
3. Train shared graph encoder (start 128-d) with structural and transition objectives; compare raw graph/WL, random frozen GNN, trained encoder without alignment, centered/orthogonal alignment learned only on training anchors, and shuffled correspondence controls. Prevent constant/degenerate embeddings; report tie and duplicate rates. Compare pair retrieval and step-delta error/cosine, including non-identical graphs. Do not tune on test.
4. Only claim search benefit if exact Lean-verified root proof rates or time improve at equal budgets against strong symbolic ranking. A static or paired-step retrieval gain alone is not proof discovery.

Base evidence: [action-delta calibration](ACTION_DELTA_RESULTS.json), [static validation](GEOMETRIC_VALIDATION_RESULTS.json), [previously inspected test](GEOMETRIC_HELDOUT_TEST_RESULTS.json). Identity already performs strongly; no robust learned rotation established. No Koopman/continuous dynamics assumption in this experiment.

## Alternative proofs of the same theorem (separate follow-up)

User question: do distinct proofs of a theorem follow similar trajectories under rotation or other simple transformations? Compare independently authored proof paths toward the same proposition, including reordered independent steps, local lemma substitutions, and genuinely different methods. Do not assume that proof irrelevance or a common terminal state implies geometric similarity. Keep the whole proposition family in one split and remove shared prefixes or account for them separately. For trajectories of different lengths, use an order-preserving alignment (e.g., discrete Fréchet or DTW) with explicit controls for length, common endpoints and trivial repetitions. Compare fitted shared transformations against identity, random pairs matched for length/endpoint, and shuffled anchor correspondences. Never fit a separate unconstrained transformation for every held-out pair. A positive result might support transferable alternatives; distinct clusters or lack of alignment are valid outcomes.

## Revised priority: untrained geometry first

User questioned why train at all when testing geometry. First measure fixed structural WL and frozen randomly initialized GNN proof-state/step representations, before optimizing learned embeddings for known cross-theory correspondences. Report common-transform transfer on independently held-out families, scale-relative ranking/ties, per-pair and global controls, duplicate fingerprints, and matched random trajectory pairs. Training can impose the geometry being tested; treat it as a separate comparison only.

[Paired-state GNN pilot](DYNAMIC_GNN_VALIDATION_RESULTS.json) is ceilinged: 10 train and 3 validation prescribed transition pairs; all policies reach MRR 1.0. No search or geometry-generalization evidence. Expand contiguous actual traces, then assess independent matched trajectories with fixed features. Avoid training before baseline measurements.
