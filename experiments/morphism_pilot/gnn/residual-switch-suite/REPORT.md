# Prospective post-GAC residual switch benchmark

This experiment asks whether alternative residual candidates that survive the same exact generalized arc consistency filter remain distinguishable beyond simple local density. It is not a trained-model result and does not use any previous heldout labels, checkpoint, or generator. The fixed protocol and case hashes were emitted before label evaluation. No case was excluded based on satisfiability. Every complete gate frontier and every immediate MRV child frontier was retained, including all-hit, all-fail, singleton, and empty fronts.

## Semantics

A finite two-sorted source signature has a selector constant g and unknown constants x_1,...,x_n. A fixed target structure has gate sort of size 4, value sort of size q, and relations R_i(g,x_a,x_b,x_c). Each relation's four gate slices are explicit ternary tables. A mapping of constants satisfies all source ground atoms iff the corresponding finite CSP has a solution. This is a finite relational interpretation benchmark, not an unrestricted term-valued theory morphism or Lean theorem-transport benchmark.

The model-visible graph uses anonymous variable/value/constraint/allowed-tuple vertices and typed incidence edges. It explicitly contains the GAC residual domains and surviving tuple tables as well as factor scopes. It does NOT contain labels, exact completion counts, solved states, costs, or proof witnesses. Never pass presentation hashes, gate ordinals, split/family labels or record IDs as learned features; these are bookkeeping only. Node ordering must not be a feature.

## Families and split

- Train: 16 Boolean XOR3 and 16 Boolean NAND3 presentations, 9 variables, 10 random triple constraints each.
- Validation: 12 affine ternary Latin presentations over 3 values, 8 variables, 8 constraints.
- Test: 12 balanced nonfunctional presentations over 4 values (8 variables, cyclic linear triple scope system) and 12 non-group Latin presentations over 5 values (9 variables, 3-partite linear triple scope system). The Latin square has an intercalate, excluded for an isotope of the cyclic group of order 5.

Each family is wholly confined to one split. Domain cardinalities 2, 3, 4/5 are disjoint across splits, providing an explicit finite typed-presentation invariant under variable/color/argument renaming. Test is deliberately severe size/language OOD. The gate skeleton shared by all families is a constructional relationship, not evidence that abstract tasks can never be equivalent. Zero exact branch duplicates were present. There is no data-derived choice of seed or split and no prior 40-presentation graph-list/NAE benchmark read. This does not claim all possible semantic equivalences have been ruled out.

Each test scope system is linear (factor pairs share at most one variable); every gate table has q^2 rows and each coordinate-value marginal q. Hence full domains survive GAC and equal factor counts and pair-factor join densities at all gate roots by construction. The label is not constrained by those density values.

## Verification and results

Run:

    python generate.py data
    python audit_strong.py data

68 presentations, 272 gate slices, 97,276,192 full assignments evaluated by an independent NumPy truth tensor; every reported candidate satisfiability agrees with an independent GAC+DFS solver. 832 additional MRV child GAC attempts. The stable input files and exact labels are separate, with frontiers.jsonl reserved for evaluation. Costs are deterministic expansions + eager child GAC calls, excluding feature extraction/ranking and the shared filter. The score is a priority, not a probability theorem.

| Split/depth | Complete fronts | Candidates | Mixed fronts | Pos/neg pairs |
|---|---:|---:|---:|---:|
| Train root | 32 | 128 | 19 | 62 |
| Train depth1 | 128 | 147 | 19 | 19 |
| Validation root | 12 | 48 | 8 | 27 |
| Validation depth1 | 48 | 144 | 25 | 50 |
| Test root | 24 | 96 | 20 | 66 |
| Test depth1 | 96 | 368 | 55 | 189 |

At test root, all 66 positive/negative sibling pairs tie in local factor density and pairwise relational-join density. Binary projection path consistency ties 33/66. At depth1 local and pair support each tie 124/189. Path consistency conditionally remains a stronger necessary filter and removes 57 test negative children, all in q4 depth1; no positives removed. After it is used identically for all rankers, 211 differing-label pairs survive across 59 mixed frontiers (66+145, 20+39). Exact downstream cost oracle is 30,290 vs 47,160 for path-consistency and pair-support priorities, 35.77% total headroom; filter costs excluded.

Without the additional PC filter, oracle is 30,369 vs 47,239 for PC score ordering. This is headroom against *local ranking over fixed GAC DFS*, not speedup against the strongest available complete solver. In q5, PC, local and pair scores tie on all 157 positive/negative sibling pairs across both depths. It drives most of the apparent cost gap.

## Strong symbolic competitor: exact factor elimination

The separate audit implements Boolean min-fill bucket elimination and reconstructs and directly verifies a complete satisfying assignment for every positive root gate candidate. All 272 labels match. An affine Gaussian decision control on all 64 XOR and 48 q3 root gate slices also agrees with the exact labels.

One measured local Python/NumPy run, first-hit/exhaust in the same unranked gate order:

| Test family | Bucket elimination, ms | GAC DFS, ms |
|---|---:|---:|
| q4 balanced | 9.23 | 65.71 |
| q5 Latin | 34.92 | 2790.82 |
| Total | 44.15 | 2856.53 |

Maximum test bucket 78,125 cells. Timing includes bucket positive witness recovery and checking; it is a single local diagnostic, not model wall-clock evaluation. This exact symbolic alternative is dramatically faster than the DFS work proxy on these small instances. Consequently the benchmark is valuable for learning residual distinctions but inadequate by itself for claiming practical neural speedup. Any later efficiency claim must include exact structure-aware solver alternatives, ranker/feature costs, matched wall-clock budgets, and actual verified target proofs.

## Prospective stronger research direction

To test the practical objective rather than tune on these 24 test cases, freeze a new, independent high-width family (e.g. larger random regular linear 3-uniform factor hypergraphs, with q-ary balanced tables). Use independent SAT/UNSAT certificates (SAT assignments; proof-trace-checked UNSAT) where exhaustive truth tensors are intractable, and allow unknown for timeouts. Predeclare sample count and seeds, do not filter cases by success or observed difficulty, and report certified subset coverage separately. Compare against variable elimination, exact SAT with preprocessing, strong local consistency and symbolic branching. Larger width does not *guarantee* neural headroom. It makes the question empirical rather than giving the model an artificially weak baseline. Keep this present suite frozen; no fitting or tuning against the test labels.
