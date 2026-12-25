# Coupled group-word robustness extension (2026-12-25)

Run `node experiments/morphism_pilot/coupled_benchmark.mjs` for five original methods or add `--hybrid` for paired common-filter comparison. Original 968 train rows, unchanged 24-wide 16-epoch MLP, seeds 17,71,271. No generated test solutions or exact labels enter ranking. Deterministic generator seeds 4100+137i: 15 generated positives, five predeclared mutations independently verified negative, one generation failure (seed 5470) recorded and not replaced. Three binary operations with words of length ≤3 or two of length ≤4; 3–6 linked axioms. Complete candidate enumeration (64,000 or 20,736) cross-checks all solution sets and partial labels. 4096 visited-node budget. Negative result only within this finite grammar; unknown is not false. Rank-only exact-checking and exact-profile filter use the same grammar. The filter uses a sound necessary abelian-exponent support pretest, not learned pruning. Generated family is related to original group-word experiment, not an independent broad mathematical field.

## Counts: original comparison

| Method | Found positives | Exhausted negatives | Unknown | Nodes |
|---|---:|---:|---:|---:|
| Raw | 10 | 1 | 9 | 55640 |
| Short+degree | 10 | 4 | 6 | 45089 |
| Exponent ranking | 12 | 4 | 4 | 29780 |
| Exact exponent filter+rank | 15 | 5 | 0 | 1529 |
| Neural 17 | 11 | 4 | 5 | 39395 |
| Neural 71 | 11 | 4 | 5 | 40723 |
| Neural 271 | 9 | 4 | 7 | 48735 |

Independent Node repeat reproduced counts. Node aggregate ms (three seed runs): raw 176/204/167; short 146/133/140; exponent rank 985/865/691; filtered symbol 768/667/573; MLP 1817/2123/1980. Hosted V8 timings were much larger for MLP; machine/load differences prevent combining them. Neither pure MLP nor rank-only improvement over the stronger symbolic baseline was observed.

## Paired ablation: same exact filter

| Seed | Symbolic nodes | Filter + MLP nodes | Difference | Correct resolutions |
|---|---:|---:|---:|---:|
| 17 | 1529 | 1570 | +2.68% | 20/20 both |
| 71 | 1529 | 1306 | -14.58% | 20/20 both |
| 271 | 1529 | 1323 | -13.47% | 20/20 both |

Mean nodes 1399.67, 8.46% lower. Three repeats from the independent experiment: symbol times 703/598/641, 1588/1111/1380, 919/723/765 ms; hybrid 919/703/733, 1565/1223/1493, 953/1040/823 ms. Hybrid slower in 8/9 comparisons, median ratio approximately 1.10. Cloud load affects timing. A separate root Node replay reproduced all exact counts and had symbol 1137.6/868.9/559.0 ms; hybrid 1289.6/814.8/628.3 ms. No established wall-clock gain. Negative cases have identical visited counts under exact filtered rankers.

Oracle order: c0,m0,c1,m1,c2,m2,c3,m3,c4,m4,c5,c6,c7,c8,c9,c11,c12,c13,c14,c15. Solution counts: [40,0,7,0,24,0,39,0,4,0,36,2,1600,20,4,768,3040,208,4608,1152].

Next: assess per-frontier ranking conditional on sound filtering, exact oracle upper bound, and streamed parallel scoring with matched resources. Report both node reduction and actual elapsed wall time. The test is not the strict Lean/Jespers end-to-end target.
