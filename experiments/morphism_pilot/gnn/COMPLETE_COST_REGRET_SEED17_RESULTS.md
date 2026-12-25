# Complete-frontier cost-regret training pilot, seed 17

All four CI jobs in [51751944560](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51751944560) passed (eight models, paired unweighted/log-regret). Test is an explicitly exploratory complete-frontier ablation on the already examined frozen corpus, not a new untouched family. Eligible training frontiers and data fixed; train-only normalization, identical initialization, epoch batch hashes and 16 fixed epochs, no held-out selection. The objective is abstract priority, not probability. Include positive-positive unequal-cost comparisons in addition to positive-negative. Results are mean deterministic first-witness work under fixed descendant traversal, not recursive learned DFS, Lean time, or calibrated likelihood.

| Heldout | Graph layers | Domain order | Strong symbolic | Unweighted learned | Log-regret learned |
|---|---:|---:|---:|---:|---:|
| Composition/product | 0 | 32.6654 | 37.2669 | 31.8120 | 32.0752 |
| Composition/product | 3 | 32.6654 | 37.2669 | 33.4586 | **28.3759** |
| Semiring | 0 | 37.4242 | 30.3939 | 25.2424 | 25.2424 |
| Semiring | 3 | 37.4242 | 30.3939 | 25.2424 | **25.2121** |

For semiring, relative to best symbolic order 30.3939→25.2121 (17.0% work reduction); composition 32.6654→28.3759 (13.1%). In all four learned configurations some arm is competitive, but only GNN composition materially benefits from weighting vs unweighted; other gains small or absent. Hit@1 for log-regret GNN .848 vs symbolic .909 on semiring, and .767 vs .812 on composition, confirming high top1 alone is not cost optimal. Do not claim robust advantage from one seed, complete groups are limited and previously examined. Need prospective complete-family validation with actual proof-transfer outcomes and real inference overhead. Results and artifact IDs in `cost-regret-seed17-summary.json`.
