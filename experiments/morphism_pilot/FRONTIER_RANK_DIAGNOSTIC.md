# Conditional frontier-ranking diagnostic and streaming experiment

Date 2026-12-25. Fixed twenty-case coupled extension of [COUPLED_AB_2026-12-25.md](COUPLED_AB_2026-12-25.md). No fitting or selection on its test labels. Frozen original 968 training states (226 positive) and deterministic old MLP reconstruction (24 hidden units, 16 epochs, seeds 17/71/271). Exhaustive solution sets label every partial mapping prefix. Necessary exponent-support filter did not drop any reachable child; actual leaves checked exactly. No Lean certificate or general theorem claim.

## Ranking after exact filtering

Independent replay: 79,928 child evaluations, 64,785 rejected, 15,143 survivors (12,013 extendible and 3,130 not extendible). 1,278 sibling frontiers; 476 have a reachable child, 209 mixed; 7,691 within-sibling positive-negative pairs.

| Method | All-case visited nodes | Positive-case nodes | Negative-case nodes | Sibling micro AUROC | Root top-1 (15 positives) |
|---|---:|---:|---:|---:|---:|
| Fixed domain order | **741** | 558 | 183 | 0.559 | 10 |
| Exponent-rank | 1529 | 1346 | 183 | 0.624 | 9 |
| MLP 17 | 1570 | 1387 | 183 | 0.281 | 6 |
| MLP 71 | 1306 | 1123 | 183 | 0.284 | 7 |
| MLP 271 | 1323 | 1140 | 183 | 0.279 | 5 |
| Oracle reachable-first | 238 | 55 | 183 | — | 15 |

All resolve all cases. Equal-filter fixed domain order is a critical stronger baseline than the previously reported exponent-ranking filter. Oracle is not an available solver: it uses exact exhaustive reachability labels and quantifies potential headroom only. Sibling micro AUROC counts ties as half. Macro AUROC (domain, symbolic, MLP17/71/271) 0.523/0.536/0.526/0.458/0.466; pooled survivor AUC 0.111/0.064/0.080 for MLP versus 0.810 symbolic is affected by cross-case score shifts. In mixed-frontier precision@1, fixed 0.445, symbolic 0.440, MLP 0.440/0.378/0.373. At @3 fixed 0.463, symbolic 0.464, MLP 0.321/0.348/0.332. At @5 fixed 0.437, symbolic 0.447, MLP 0.313/0.334/0.320.

Root first-reachable rank vs positive per-case visited-node count Spearman 0.828/0.785/0.859 for MLP. c8 dominates costly errors: MLP 759/770/815 nodes, fixed 15, symbolic 635, oracle 4. Negative cases consume identical nodes regardless of ordering. ML weighted-BCE scores not calibrated probabilities.

OOD diagnosis: original fitting maxLength always 3, with normalization scale floor 1e-8, so maxLength=4 clips to +8. On length-4 frontiers, MLP sibling AUROC 0.130/0.142/0.133 vs fixed 0.566. On length-3 three-operation cases MLP 0.559/0.548/0.549 vs fixed 0.546, but first-proof costs remain worse (1360/1105/1113 vs 543). This suggests both feature support mismatch and expensive early false branches, not a single classifier-quality explanation.

**Exploratory only**: reversing scores on this already inspected test (test-informed; not valid held-out performance) yields 637/851/852 all-case nodes; not consistently better than fixed 741. Correct original high-score convention confirmed. Do not select sign or train on these test data.

## Real Node worker pipeline

Same common exact filter, same deterministic per-frontier DFS; pipeline dispatches 16 candidate indices per batch, filter worker(s) send only survivors to neural worker, overlapping subsequent exact-filter jobs; frontier waits for scores, global stable sorting then exact DFS. CPU worker counts are matched; main verifier common; no simulated timing or speculative branches. 420 method/case/seed checks matched exact decisions. Three seeds × 20 cases. Model fit excluded, startup/init/IPC/termination included.

| Method | Total wall seconds | Excluding measured startup/init seconds |
|---|---:|---:|
| Direct symbol-rank | 2.122 | — |
| Direct hybrid | 2.651 | — |
| Symbol worker 1 | 12.664 | 2.012 |
| Symbol workers 2 | 18.508 | 2.949 |
| Pipeline filter 1 + neural 1 | 17.765 | 4.329 |
| Symbol workers 3 | 25.497 | 3.579 |
| Pipeline filter 2 + neural 1 | 23.572 | 4.913 |

All methods solved 45 positive and 15 negative trials. Symbol node total 4587, hybrid 4199. Worker same-method calls match sequential exact ordering; 5211 baseline filter messages; pipeline 6517 total filter/rank messages, 7068 surviving scores, rank queue peak 9. Cold pipeline appears slightly faster than equally many symbolic workers, but this is confounded by fewer repeated costly exact-table initializations. After startup/init, pipeline 2/3 is 1.468x/1.373x slower. Direct serial is fastest. Work granularity too cheap; IPC and feature inference dominate. This is not an acceleration claim.

## Next experiment

Train on group-local sibling-order losses using independently selected diverse training families/cases, including variation in word bounds; hold test data and target family out. Compare same-architecture BCE with pairwise/listwise ranking, fixed-domain filtered, symbolic-ranked, learned-ranked, oracle as diagnostic. Use matched budgets and wall time, count first-proof nodes and exact certificates. Report per-frontier metrics, not just pooled classification. Keep symbolic filter sound; no learned pruning. Test warm persistent workers and coarser batches on expensive real Lean verifier tasks, not artificial delays. GPU currently unmeasured.
