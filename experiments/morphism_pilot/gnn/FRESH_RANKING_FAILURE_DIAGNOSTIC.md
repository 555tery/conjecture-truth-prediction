# Fresh relational ranking failure: independent diagnosis

2026-12-25. Frozen models from the existing 12-checkpoint comparison; no training, score tuning or exclusions on this evaluation corpus. All strategies use the same exact generalized arc consistency (GAC) filter, least-unresolved-variable selection and candidate grammar. The difference is ordering of survivors, not soundness or completeness.

## Full recursive exact search

All 40 independent finite marked relational/list-CSP roots solved by every method; each witness validated, no neural pruning. Scores are computed for all surviving siblings at each recursive branch, rather than replaying fixed subtree costs.

| Ordering | Total search work units |
|---|---:|
| Grammar | 2191 |
| Strong symbolic | 945 |
| Frozen learned, range over 12 checkpoints | 1350–2917 |

Best learned: composition GNN listwise, 1350 (+42.9%); one presentation win, 24 losses, 15 ties. Composition GNN BCE 1640. Pooled MLP approximately grammar (2188–2203). Local single-thread wall times: symbolic 1051 ms, learned 6528–11697 ms, including graph construction and scoring. These are finite exact-search measurements, not Lean kernel throughput or GPU measurements.

## Why the symbolic ranking wins

GAC retains a value only if it has support in each adjacent constraint, but it does not guarantee a globally compatible completion. The symbolic ranking uses the propagated domains D: sum over constraints of log(allowed tuples on D / product of |D|). It therefore measures remaining local slack, not a proof of satisfiability.

A minimal example is a selector connected to a triangle. Selecting the outside color leaves three colors per triangle vertex (6/9 allowed pairs per inequality); selecting the inside color leaves two (2/4). Both survive GAC; the two-color triangle cannot be completed. The symbolic scores are 3 log(2/3) = -1.216 and 3 log(1/2) = -2.079. The composition listwise GNN assigns 0.719351 to the feasible child and 0.720206 to the impossible child; this mistake adds 3 units of work to the successful cost 8.

Of 483 complete frontiers (446 nonempty, 430 with at least two children), 55 are mixed: all 91 feasible/infeasible sibling pairs are correctly ordered by symbolic priority, without ties, and 55/55 mixed frontiers have a feasible first child. Grammar first child is feasible in 28/55. All 91 positive siblings also have strictly larger propagated domain-size product. This is a deliberately diagnostic family; it does NOT establish that the symbolic rank is a universally optimal heuristic.

## Architectural information loss and distribution shift

Exact independent signature audit: in all 446 nonempty frontiers, siblings have identical role-wise multisets of node features and edge-type histograms. All 1,429 unordered sibling pairs collide under the pooled MLP representation, including all 91 positive-negative pairs and 415 unequal-cost positive-positive pairs. Consequently any MLP with this same aggregation has identical mathematical input for those siblings regardless of weights/training. Floating rounding noise is not reliable discrimination. All six frozen MLPs exhibit near ties (within 1e-6) for every positive-negative pair; they choose a negative first candidate in 27/55 mixed frontiers.

Typed, degree-normalized WL diagnostic: at depth 0, 91/91 cross-label pairs collide; depth 1, 81/91; depth 2 onward, 0/91. This is not a proof that the actual trained GNN can realize all WL distinctions, but no corresponding structural collision obstruction was found for the 3-layer GNN. Composition pairwise/listwise/BCE GNNs correctly rank 55/77/57 of 91 pairs; expanded counterparts 47/37/21. All fail to match symbolic ordering.

The graphs encode original source/target facts and explicit partial assignments, not the GAC fixed-point domains or local tuple-support fractions. Thus both strategies use the same safe rejection filter but their ranking inputs are not information-matched. New graphs average 478 nodes and 1192 edges versus training averages about 127–131 nodes and 280 edges. Fresh node p95 844 exceeds the training maxima 397/185 for the compared policies. Feature channels 8, 9, 10, 11, 23, 31 (quantifiers, connectives, elements, facts, ternary arity, finite target) were identically zero during training; 51.95% of fresh nodes activate at least one. No data-driven gradient was available for those channels. This is an out-of-distribution diagnostic, so the existing checkpoints should not be interpreted as a trained test of a representation that includes propagated domains.

## Sibling-order oracle headroom

Fixed descendant-cost replay at every complete frontier gives symbolic cost 9002 versus an oracle cost 8814: only 188 units (2.09%) available even with perfect sibling ordering. Mixed frontiers have symbolic = oracle = 1391; grammar 3009. All-positive frontiers total symbolic 3139 vs oracle 2951, all-negative invariant 4472. Among 415 unequal-cost positive-positive pairs symbolic ranks 170 correctly, ties 225 and reverses 20. These figures are sibling-order replay, not a bound on optimal full recursive search. The learned deficit persists after removing each model's worst presentation.

## Next experiment, pre-specified before new data

1. Keep exact filtering and completeness unchanged; never prune using a learned score.
2. Expose propagated domain masks/sizes, per-constraint support counts/fractions and the symbolic baseline score to the learned ranker; represent assignment wiring rather than only pooled counts.
3. Learn a residual priority on top of the strong symbolic order, with confidence/fallback; the score is a priority, not a calibrated probability. Compare a plain derived-feature MLP, GNN with derived features, residual combination, and the unchanged strong symbolic baseline.
4. Generate NEW training and validation families with meaningful mixed and cost-asymmetric frontiers after the strong symbolic ranking; avoid test tuning. Freeze held-out families before fitting, separate by theory/presentation including isomorphic variants, audit exact graph and feature overlaps.
5. Compare all methods on the same survivors, actual recursive work and end-to-end wall time, including graph construction/inference, paired by presentation. Require stable gains on untouched families and actual Lean theorem-transport tasks before claiming usefulness.

Independent diagnostics agree: same exact filter, different and unequally informative ranking features. Bigger networks or more training alone cannot repair the pooled MLP collision. Neither the new input nor a residual scorer has yet been validated as an improvement.
