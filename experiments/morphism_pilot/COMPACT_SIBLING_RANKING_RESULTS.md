# Sibling ranking objectives for compact group-word MLP

2026-12-25. Score is a continuous abstract priority in [0,1], not a calibrated probability or a proof decision. No learned pruning. Both experiments separately predeclared deterministic new test cases before evaluating rankings. The old coupled test and the strict Jespers/Burnside target were not used as fitting data.

## Original training support, objective ablation

The original 968 training records contain 226 positives (195 of these are complete successful leaves). Under common exact exponent-profile filtering only 291 survivors, 57 sibling groups and **5 heterogeneous 0/1 groups (64 records, 289 positive-negative pairs)** remained. An involutive-endomorphism group contributes 256 of those pairs, and two groups are renamed presentations. Original validation yields 2,414 survivors/173 groups but only 9 mixed groups, all from the mixed-associative presentation. No test-based hyperparameter selection.

The new coupled holdout generation used seeds 9100+173i, i=0..15, original generator grammar, first 10 arity 3-operation length 3, last six 2-operation length 4, first 5 mutated RHS, one generation failure seed 11003, not replaced. 20 cases: 16 positive and four negative, all exact. 1,132 surviving sibling groups/173 mixed; 69,809 pairs are correlated. Fixed width24, 16 epochs, three seeds, group-based losses on same 64 rows for BCE-mixed/pair/list; survivor-BCE (291), old BCE (968) are separate controls.

| Method | Nodes seed 17 | 71 | 271 |
|---|---:|---:|---:|
| Short domain after exact filter | 1602 | 1602 | 1602 |
| Symbolic rank | 1641 | 1641 | 1641 |
| Old BCE | 1228 | 1279 | 1274 |
| Survivor BCE | 1387 | 1314 | 1462 |
| Same-support BCE | 1523 | 1521 | 1354 |
| Pairwise | 1595 | 1561 | 1429 |
| Listwise | 1496 | 1406 | 1310 |
| Oracle diagnostic | 1072 | 1072 | 1072 |

All bounded decisions exact. Listwise moderately improves same-support BCE search nodes but loses old BCE. No robust wall-clock advantage. Limited mixed-group training supervision, not reliable evidence of cross-domain generalization.

## Expanded independent presentation support

Predeclared 35 presentations × 5 word bounds = 175 cases. Train 26 presentations × bounds 2–6: 306,336 nonroot exact states, 78,485 sound-filter survivors, 340 groups, **93 mixed groups/13,968 rows/691,128 possible pos-neg pairs**. Mixed groups by bound 2/3/4/5/6: 0/9/23/28/33. Train families: flexible/alternative; medial/paramedial; left/right invertive; Jordan/power; ternary diagonal permutations; nested ternary slot exchanges; unary-binary diagonal transport; unary-binary side transport. Five of eight provide mixed pairs, zero-pair families retained. Strong imbalance and related presentations mean pair count is not independent evidence. Validation binary cyclic rearrangements had zero mixed groups; no validation search/tuning. Heldout ternary unary transport and ternary nested cyclic rearrangements, distinct presentation IDs but related group-word structure/arity transfer; **not unrestricted cross-domain generalization**.

Cap per training mixed group fixed to at most 32 positive and 32 negative records by FNV-1a hash, equal group weight. 3,732 sampled rows, 1,408 positive, 40,648 pairs. Compact MLP width24, same input moments and initialization, 16 full-batch Adam steps lr .015; group-balanced BCE, pairwise logistic and listwise positive mass with same data. Independent exact unpruned Cartesian checks agree with all heldout assignments; no learned filtering.

| Method | Macro within-sibling AUROC 17/71/271 | Search nodes each seed | Wall ms 17/71/271 |
|---|---|---:|---|
| Symbolic rank | 0.639 / 0.639 / 0.639 | 10034 | 1851 / 1606 / 1870 |
| Group BCE | 0.836 / 0.863 / 0.914 | 10034 | 5171 / 4578 / 4983 |
| Pairwise | **0.908 / 0.966 / 0.921** | 10034 | 5856 / 5378 / 4467 |
| Listwise | 0.667 / 0.670 / 0.697 | 10034 | 5243 / 5126 / 4887 |
| Short domain order | — | 10298 | — |
| Reachability oracle | — | 10034 | — |

540 exact bounded decisions: 30 cases (12 positive, 18 negative) × 6 methods × 3 seeds. All learned models MRR/top1=1 on 76 positive groups, symbol MRR .759/top1 .737. Pairwise micro AUC .919/.967/.934; BCE .870/.895/.927. Only 22 informative sibling groups in heldout with 236,820 pairs; many are nested bounds and correlated. Ranking quality improved but **no node or wall-clock advantage** over symbolic; negative exhaustion dominates, and existing ordering already cheap on successful branches. The source and raw output should be archived alongside this experimental report when materialized; this document is not a substitute for executable reproduction.

## Continuous cost-aware objective

For a branch with exact extendibility h_i and fixed-policy search cost c_i (first witness if positive, exact exhaustion if negative), marginal regret of choosing i before j rather than j before i is Δ_ij = h_j c_i - h_i c_j. Favor i if negative. Both positive: faster first-witness branch first; positive versus negative: weight by avoidable false subtree cost; both negative: tie. Use capped or log-scaled regret-weighted pairwise loss, with normalized group/presentation weights. For finite exact oracle, optional U_B=average budget success utility from uniform sibling order can provide soft target; no claim score represents probability. When Lean proof search is incomplete, use bounded success/failure costs, not mathematical false labels. Primary metric is actual first certificate under equal wall and compute budgets, with exact verification, never score threshold pruning.
