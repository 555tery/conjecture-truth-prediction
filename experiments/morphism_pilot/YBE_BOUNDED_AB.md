# Expanded exact YBE search: fixed-model comparison

Related extension of the previously inspected rack/YBE family, not a new independent hold-out. Fixed train-only MLP for seeds 17,71,271. Enumerate pairs of nonempty reduced words of maximum length 4,5,6 in two variables. Projection coordinates allowed, at least one word length >1; necessitate invertible abelianization matrix and exact matrix braid equality, then exact free-group braid equality and two-sided inverse word witnesses within the same bound. Matrix condition independently checked against 3×3 matrix multiplication; no finite-group sampling. Exact oracle enumerated separately, not input to rankings. Compare raw, short-word then lex, neural rankings with common necessary-filter pool; one warmup + four rotating repetitions, medians, same ten-certificate stop. Preparation and oracle times separate.

| max length | raw pairs | admitted | exact bounded reversible braid pairs |
|---|---:|---:|---:|
| 4 | 25,600 | 76 | 12 |
| 5 | 234,256 | 2,864 | 16 |
| 6 | 2,119,936 | 2,864 | 16 |

At length 6 every seed visited 2 candidates to its first certificate under neural ordering versus 4 under short-word priority. However for 10 distinct certificates neural required 107–153 visits against 50 for short-word priority, and 105–106 ms versus 14–20 ms (excluding common pool preparation). Exact filters account for most of the combinatorial reduction. No runtime benefit; no mathematical novelty claimed and no Lean certification of these pairs. See [raw output](results/ybe_bounded_ab_2026-12-25.json) and run `node hard_cases.mjs`.
