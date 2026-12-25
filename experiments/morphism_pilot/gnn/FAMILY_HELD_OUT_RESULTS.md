# Family-held-out graph rankers, 2026-12-25

Frozen run [51748479115](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51748479115), commit b232b1153bbdad52c22091f770b10c5b7a12c6ce. Six CPU models trained successfully and produced checkpoints, predictions and reports. The exact generated corpus has 39,102 states: train 11,018 order/Boolean (4,353 positive); validation 13,903 word monoid (4,903 positive); test 14,181 commutative semiring (5,181 positive). Groups, racks, braces, Burnside and held-out target families are excluded. Label means extension within the finite candidate grammar, not unrestricted provability.

Both models use anonymous typed graph input. The 0-layer model pools node features and relation histograms; the 3-layer model performs message passing. Width 32, weighted BCE, CPU PyTorch 2.7.1, three seeds, per-seed checkpoint selected using validation AP.

| Layers | Seed | Test ROC-AUC | Test AP | Test batch ms/graph |
|---|---:|---:|---:|---:|
| 0 | 17 | 0.68246 | 0.51445 | 0.06080 |
| 0 | 71 | 0.68581 | 0.52075 | 0.04756 |
| 0 | 271 | 0.63685 | 0.48073 | 0.07648 |
| 3 | 17 | 0.66501 | 0.49548 | 0.17226 |
| 3 | 71 | 0.69139 | 0.52731 | 0.17458 |
| 3 | 271 | 0.69104 | 0.51497 | 0.17226 |
| 0 mean | | **0.66837** | 0.50531 | 0.06161 |
| 3 mean | | **0.68248** | 0.51259 | 0.17303 |

The GNN average test AUC is higher by 0.0141, but one of three seeds is worse; average precision improvement is small (0.00728). Batched CPU scoring is about 2.81 times more expensive. These are classification/ranking metrics on an unseen theory family, not solver-level timing or proof discovery; neither model is calibrated. No wall-clock solver acceleration or GPU result claimed. See the machine-readable summary for artifact IDs and full metrics. Further tests must use the frozen checkpoints, matched search budgets, and an unchanged held-out family.

