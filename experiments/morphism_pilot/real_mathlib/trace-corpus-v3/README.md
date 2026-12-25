# Independent expanded actual Mathlib focused-trajectory corpus (v3)

V3 is prospectively frozen before extraction. Its 14 modules (7 train, 7 validation) belong to six families: group, linear algebra and polynomial (train); simple graph, ideals and connected topology (validation). They total 12539 source lines by newline splitting, selected by file length and mathematical module family only. No v1/v2 source module is re-elaborated. New held-out reserve: Mathlib.Analysis.Convex.Basic; previous Order.Interval reserve remains excluded. Both reserve families are excluded from graph dependency features. Validation families are excluded from training features. Exact module paths, file blob SHAs and pinned Mathlib commit in cohort.json.

Run from experiments/morphism_pilot after `lake exe cache get`:

    bash real_mathlib/trace-corpus-v3/run.sh /tmp/actual-trace-corpus-v3

The v2 extractor and packer safety contract is retained (see ../trace-corpus-v2/README.md). This is a focused tactic state sequence, not a full theorem proof; rejected transitions remain barriers. No new graph schema, no model fitting, and no semantic bridge labels. The audit additionally reports nonterminal length histograms and numbers of contiguous windows of length 2, 3, 4 and 5 after excluding terminal closures. Window counts overlap and are not independent observations. Compare held-out theorem/family groups, not randomly split neighboring windows. Raw trace events may repeat or share states across splits; downstream experiments must explicitly exclude raw overlap and report canonical fingerprint overlap separately before inferring out-of-family generalization.

The outputs retain the v2 filenames and schemas in a separately named artifact. `trace-{train,validation}.jsonl` stores all accepted transitions; `evaluator-events-{train,validation}.jsonl` stores metadata/barriers. Neither metadata nor IDs are model features. Deduplicated train/validation files are ancillary. `audit.json` provides counts. Do not use the reserve, nor choose modules after seeing results.
