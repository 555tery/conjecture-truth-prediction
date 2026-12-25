# Independent next-step validation corpus (V4)

Frozen before extraction, 17 modules and 14,270 source lines. Fresh training families (category theory limits, measure theory, ordered fields and p-adic valuation) and held-out validation families (normed spaces, derivatives, field theory and localization). Selection used only module families and source line counts, not tactic traces. All module source blobs checked at the pinned Mathlib commit. Previous V1–V3 modules and both reserves excluded; V4 validation family prefixes absent from training dependency features.

Run from experiments/morphism_pilot:

    bash real_mathlib/trace-corpus-v4/run.sh /tmp/actual-trace-corpus-v4

Same schema, safety contract, chronological barriers and audit as V3. Outputs trace-{train,validation}.jsonl, evaluator-events-{train,validation}.jsonl, audit.json and ancillary deduplicated files. Restrict causal feature input to the before-state of the next step and the actual previously executed contiguous prefix; next-step labels, target after-state, and its goal delta belong only to evaluation. Terminality can be reported as a target stratum, not used to select references at inference. Exclude raw cross-split overlap, report canonical overlap; group confidence intervals by theorem. No reserve execution or after-the-fact reselection. A trace corpus alone is not a candidate-generation/search benchmark.

The first V4 extraction failed re-elaborating a source with a private declaration (Normed.Operator.Basic), before packaging. Technical-failure handling now attempts every preregistered module, records failed module names and full extractor logs, and packages only successfully extracted modules; no module replacement, no source modification, no outcome-based exclusions. Source hash mismatches still fail hard. Report all exclusions with the results.
