# Independent actual Mathlib focused-trajectory expansion (v2)

This preregistered cohort is separate from the v1 audit. Its six modules are recorded in [cohort.json](cohort.json) with pinned Mathlib commit, file blob SHAs and line counts. They were selected by source module family/length before any v2 tactic traces were observed. Train families: List and Nat. Validation families: Finset, Filter and MetricSpace. The former test reserve (Mathlib.Order.Interval.Set.Basic) is not re-elaborated, exported or analyzed. No reserve labels used. Dependency gate excludes Mathlib.Order.Interval (entire family) throughout new features and the validation families from training features. Old v1 files/artifacts are not overwritten.

Run from experiments/morphism_pilot after `lake exe cache get`:

    bash real_mathlib/trace-corpus-v2/run.sh /tmp/actual-trace-corpus-v2

V2 drops the original atomic whitelist. Every original executable non-container tactic node with a nonempty focused pre-state is considered as one observed composite action. This includes compound tactics but does not enter their bodies, avoiding speculative branch labels. Synthetic non-container tactic nodes become opaque gap barriers, not accepted transitions. Sequence/by/token wrappers permit traversal. Parent theorem must be present and contain no direct sorry; module elaboration must be error-free. Each disappeared goal must have an actual assignment without sorry. Open or invalid telescopes and disallowed dependency symbols are rejected.

Graph features retain only the shared anonymous proof-state DAG at depth one, never declaration names, tactic text, proof values or evaluator metadata. Metadata includes source byte spans, traversal ordinals, observed by-block IDs and actual ordered MVarIds; accepted raw transitions and rejected barriers are retained separately from the model's deduplicated split files. Contiguous focused paths require matching actual ordered goal IDs, exact raw graph hashes, consecutive event ordinals and nonoverlapping source spans. They cannot certify whole-theorem completion. This is an observational cohort for fixed-embedding experiments; no network training or test-reserve evaluation.

Outputs are train.jsonl/validation.jsonl (deduplicated), trace-train.jsonl/trace-validation.jsonl (all accepted events), evaluator-events-*.jsonl (provenance and barriers), evaluator-only.jsonl, audit.json. There is deliberately no test output. Cross-split equality check uses raw anonymous hashes, not graph isomorphism.
