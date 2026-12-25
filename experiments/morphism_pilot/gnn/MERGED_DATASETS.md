# Merged synthetic graph corpus, manifest v1

No coupled, Burnside, group-action, rack, brace, or evaluator outputs were read or incorporated. The corpus contains 84,825 states across 540 generated presentations; this is the pool, not the training sample count. Three exact graph corpora are versioned by SHA-256 in `MERGED_MANIFEST.json`. All 39,102 original frozen payloads matched the full corpus canonically (nodes and unordered edge triples); original test/validation unaffected.

## Frozen membership policies

| Policy | Train | Validation | Test | Reserved |
|---|---:|---:|---:|---:|
| original | 11,018 | 13,903 | 14,181 | 45,723 |
| augmented-original | 56,741 | 13,903 | 14,181 | 0 |
| fresh-expanded-strict | 59,626 | 11,018 | 14,181 | 0 |
| fresh-composition-heldout | 11,018 | 14,181 | 59,626 | 0 |

Original: unchanged frozen benchmark; extension excluded. Augmented-original: order/Boolean and both typed extensions train, original word-monoid validation and commutative monoid/semiring test unchanged. No original validation/test rows train, but category composition and word-monoid share structural composition, so this is named-family/presentation-disjoint augmentation, not maximum-breadth OOD.

Strict fresh policies group the free-word monoid, acyclic category and constructor/product families together as broad composition/product transfer; order/Boolean is a separate group, commutative monoid/semiring another. Fresh-expanded-strict trains the whole composition/product group, validates order/Boolean, tests commutative-semiring. Fresh-composition-heldout trains order/Boolean, validates commutative-semiring, tests the full composition/product group. Fresh runs require random initialization and predeclared settings; do not report original benchmark metrics or reuse earlier checkpoints trained/selected on their test families. These groups are deliberately conservative, not proof of total semantic independence.

The loader must fit normalization on actual selected training graphs only. The audit independently counted feature one-bits, computed means and variance (zero variance→std1) and matched all six previous frozen checkpoints bitwise. For pairwise/listwise training only the subset actually used for that objective should supply normalization, not unused corpus rows.

## Exact sibling frontier training

`sibling-frontiers.jsonl.gz` indexes each observed state as child of every parent partial assignment obtained by removing one non-forced mapping, grouped by (presentation,parent,next symbol). Every observed child retains the original graph ID and exact label. Parent graph or label can be absent, and unobserved candidate labels are never fabricated. A group can have only one observed child: use only groups with both a positive and negative surviving child for pairwise or listwise training.

Filter is common and sound: each individual source axiom must admit a completion on its own involved symbols under the current partial state, plus feasibility of the nondegeneracy condition. Projection counts recomputed independently from exact semantic normal forms. This is necessary, not sufficient, for a global completion. All 28,225 positive states survive. Negative survivors 5,889, total 34,114. Mixed sibling groups/pairs: order 376/1,740; word 473/4,222; commutative-semiring 693/5,101; category 566/896; constructor 205/900. Total 2,313 groups and 12,859 positive-negative pairs, but only 436 mixed groups/1,264 pairs have complete **surviving-domain** observation. Repeated children/parents and presentation-level dependence mean these counts are not independent statistical trials.

For pairwise, train on score differences within each group. Listwise with full observed survivor domains has exact candidate coverage; sampled incomplete groups can support partial pairwise training but do not claim exhaustive frontier performance. Group/presentation weights recommended, so large groups don't dominate. Evaluate on held-out families, use only common sound-filter survivors, and include deterministic candidate grammar order and local support-score baseline. No global class posterior, likelihood calibration or theory-wide existence claim follows from pairwise ranking.

`symbolic-priorities.jsonl.gz` maps survivor graph IDs to label-free priority: sum across source axioms of log(locally satisfying completions / all possible local completions), higher preferred. This uses only individual axiom support counts, never joint completions or labels. It recomputed and matched all 84,825 filter flags independently.

## Reproduction (scripts only under version control)
Generate three source corpora via their documented JS generators. Then:
```sh
python merged-manifest.py BASE OUT
python sibling-frontiers.py BASE OUT
python symbolic-priorities.py BASE OUT
python merged-manifest.py BASE OUT --materialize fresh-expanded-strict --destination OUT/fresh-expanded-strict.jsonl.gz
```
Materialization is optional; the assignment and frontier manifests are enough for a streaming trainer to select IDs from source graph files. `MERGED_MANIFEST.json` includes exact source and frozen hashes, per-policy class counts, presentation counts, independent train moments, schema and collision checks. `assignments.jsonl.gz` is the row-level membership file; no raw corpora or generated manifests need be committed. The scripts reject schema mismatch, duplicate IDs, changed source hashes, cross-split exact graph or base-presentation payload collisions, and cross-split 5-round base WL fingerprint collision. The latter is a diagnostic rather than complete graph isomorphism testing. All 84,825 graph payloads unique, no conflicting labels, no detected cross-split base graph/WL matches.

`FRONTIER_MANIFEST.json` and `SYMBOLIC_PRIORITY_MANIFEST.json` summarize sidecar coverage and hashes. No training was launched during this audit.
