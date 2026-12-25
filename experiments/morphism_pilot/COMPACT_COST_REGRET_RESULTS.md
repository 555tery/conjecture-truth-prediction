# Compact cost-regret priority pilot

> **Leakage audit correction (2026-12-25):** rotation-ab:3 and rotation-ac:3 are exact renamings under a global cyclic permutation of the ternary operation's arguments of train factor-ab:3 and factor-ac:3. All observed node savings occurred on these two test cases. This is an equivalence-transfer experiment, **not a disjoint-theory generalization result**. Do not include it as primary evidence of performance on novel theories. The other eight positive cases were already optimal and the one negative was exhausted. See [presentation-overlap.json](presentation-overlap.json) and [presentation_overlap.mjs](presentation_overlap.mjs).

2026-12-25, a separately predeclared related-family group-word experiment. No previous coupled-test or Burnside/Jespers labels used for training. Exact common symbolic filter; 19 training instances, 2 validation instances, 11 heldout (10 positive, 1 negative), exact full Cartesian oracle cross-check. 468 mixed training groups/2800 raw rows/3056 pairs, cap32/class samples 2428 rows; 266 negative children with exhaustive cost >1; 20 mixed groups with differing positive baseline costs. 429 heldout mixed groups/864 positive-negative pairs. Compare score priority, not calibrated probability. This is a small related-template test, not unrelated mathematical domains.

Three seeds, same width24 and fixed training schedule. Baseline exact filter followed by short domain order, symbolic support rank, BCE, pairwise, cost-regret weighted pairwise, oracle diagnostic. Cost weighting log1p of avoidable failed subtree cost or positive-positive first-witness cost difference, group normalized. Results of 198 exact bounded decisions:

| Method | Positive nodes (17/71/271) | Total nodes | Wall ms (17/71/271) |
|---|---|---|---|
| Short | 91/91/91 | 224/224/224 | 454/222/257 |
| Symbolic | 91/91/91 | 224/224/224 | 480/251/237 |
| BCE | 44/46/46 | 177/179/179 | 421/226/273 |
| Pairwise | 46/46/46 | 179/179/179 | 418/232/289 |
| Cost regret | 46/46/46 | 179/179/179 | 293/257/265 |
| Reachable-first oracle | 40/40/40 | 173/173/173 | — |

Positive nodes about 49.5% fewer, all-case nodes 20.1% fewer than either baseline. Actual wall time not robust across seeds; very small tasks and timing noise. Cost-sensitive local regret (units of fixed baseline work) short/symbol=889, BCE 198/182/346, pair 116/104/118, cost-regret 133/98/56. Pairwise AUC .952/.906/.971; cost regret .902/.921/.970; BCE .859/.858/.825. This shows modest average local regret improvement, not uniformly better.

**Critical scope**: all savings arise from two related rotated-factor cases. Eight positive composite consistency cases reach four nodes under every method, and sole negative is fixed 133. Case order composite-ab:2/3, composite-ac:2/3, composite-abc:2/3, composite-a:2/3, rotation-ab:3, rotation-ac:3, rotation-abd:3. Exact solution counts 8,44,8,48,8,44,8,48,8,8,0. Full filtered tree sizes 57,449,57,465,57,449,57,465,169,169,133. Short/symbol nodes [4,4,4,4,4,4,4,4,50,9,133], pair/regret all [4,4,4,4,4,4,4,4,7,7,133], BCE17 last positives 6,6, oracle 4,4. All candidate maps exactly verified. Additional source/raw report to be archived after materialization.

Next: difficult positive cases from newly reserved families, not selection on these observed gains. Compare actual Lean verification wall time, fixed resource budget and matched exact filters; retain negative results.
