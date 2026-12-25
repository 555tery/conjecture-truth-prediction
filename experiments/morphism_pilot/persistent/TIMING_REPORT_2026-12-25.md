# Persistent actual Lean proof measurements — feasibility (2026-12-25)

Commit `c81e8aa97fa17f67974611f18c539094f5d7740f`, [Actions run 51776741977](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51776741977), both jobs green. Each target has a fixed candidate slate, generated before measurements; one full unmeasured warmup, then five deterministic shuffled passes. Timed monotonic wall (save/restore + Meta apply + stock solveByElim + actual kernel/axiom audit), raw heartbeats; excludes imports, feature/slate construction, warmup, logging, policy overhead. No hidden labels generated. All outcomes stable across repeats; no incomplete targets. Quantiles below use observed sorted value at floor((n−1)p), not interpolation.

## Auditable raw artifact bundles

- [Current Mathlib](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51776741977/artifacts/17844298572), job 160066536978; Actions-upload SHA256 ZIP `3c5903d3848107c2fd8e51f7e4970ae58637f4e99319d196d6023dc71054830b` (74,130 bytes).
- [Historical Mathlib A](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51776741977/artifacts/17844663080), job 160066536675; Actions-upload SHA256 ZIP `2058e52bc46d62d161e29449ca86ba9e01c9e0cd743ee5d0c819e03e32f0a588` (6,349 bytes). A = 196c5943d1af9553dc818e99a03e8e0646b12e32, Lean 4.37.0-rc1.
- Artifact digests are reported by upload-action job logs; not independently rehashed from downloaded ZIPs. JSONL rows, query summaries, and raw Lean log are in the bundles.

## Outcomes

| Dataset | Distinct pairs | Measured trials | Certified | Apply failed | Stock unresolved |
|---|---:|---:|---:|---:|---:|
| Current train (7 targets) | 168 | 840 |25 (5 distinct)|125|690|
| Current val (5 targets; one empty slate) |78|390|0|260|130|
| Historical Galois val (1 target) |11|55|0|20|35|

Five accepted pairs are on List/Finset; no validation positive and no solved Galois target. Failures are bounded unknowns, not disproved propositions.

## Warm per-trial elapsed milliseconds

| Dataset | Min | Median | p90 | p99 | Max |
|---|---:|---:|---:|---:|---:|
| Current train |.029080|.370862|1.853329|5.204194|6.431536|
| Current val |.027534|.173073|1.201365|1.621394|2.441854|
| Current overall |.027534|.345449|1.513984|5.073972|6.431536|
| Historical Galois |.246769|1.328860|10.036943|10.817900|10.887100|
| Current certified |.187489|.803067|1.488548|1.541130|1.541152|
| Kernel+axiom (certified) |.088617|.125636|.268164|.282475|.332908|

Raw HB medians train 7,525; val 4,372; current overall 7,164; historical 25,053. Current measured trials total .876967 seconds, historical .203972 seconds. Across 5 repeated trials of each pair, median max/min wall ratio 1.216 current / 1.118 historical. First lazy library index generation on current 6.731553s (all seven train queries 6.787684s; five val queries .153095s); historical Galois 2.412685s. This is separate from warm candidate-check time and cannot be credited as a ranking-policy gain.

Earlier current-only run 51776558281 also green: 1,230 trials, 25 accepted, wall median .276497 ms, max 4.835033 ms. The two jobs ran on different runners; timing varies and no pooled speedup claim is warranted.

## Interpretation and next step

No learned policy advantage has been established. The validation sets have zero successes; mean or median first-solution savings cannot be computed on them. Current median individual candidate checks below 0.4 ms make neural inference overhead material even before preprocessing. A policy with overhead T must save more than T in real checked candidate costs per query, not merely fewer abstract nodes. Explore prospectively frozen, harder certified source-theorem workloads and an in-process native ranker; preserve direct proof/axiom audits, repeated warm measurements, distinct query families, and separate startup/preprocessing/inference/checking costs. Do not select or inspect hidden labels until protocol and model frozen.

