# Fresh complete relational interpretation evaluation, 2026-12-25

All 12 frozen sibling ranker checkpoints from [CI 51750852896](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51750852896) replayed on a completely new finite marked-relational list/GAC family with no fitting, checkpoint selection or test tuning. Fresh source generator and manifest: [fresh-relational-list-gac.py](fresh-relational-list-gac.py), [FRESH_LIST_MANIFEST_SUMMARY.json](FRESH_LIST_MANIFEST_SUMMARY.json), [evaluate_fresh_complete.py](evaluate_fresh_complete.py). Fixed finite interpretations and exact CSP labels, not general theory-level Lean proof portability.

The v2 predeclared structured catalog comprises 40 canonically distinct presentations; every structurally reached parent through depth 2 is included, not only mixed outcomes. All surviving children emitted. 483 complete frontiers, 1,300 exact children, 55 mixed, 284 multi-all-positive, 91 multi-all-fail, 16 singleton and 37 empty (all-positive/fail totals including singleton 288/103). File hashes and exact child costs independently checked. NumPy checkpoint inference parity independently confirmed against 144 archived scores (max absolute difference ≤1.79e−7).

| Comparator | Total deterministic subtree work |
|---|---:|
| Grammar order | 10,782 |
| Strong local GAC symbolic | **9,002** |
| 12 learned variants | 9,776–11,065 |

Every learned model is worse than strong symbolic, by 8.6%–22.9%. Six MLP variants match grammar-order mixed work 3,009, vs symbolic 1,391. GNN mixed costs 2,002–3,395, none beats symbolic. Multi-all-positive learned 3,182–3,356 vs symbolic 3,123; all-fail work 4,436, singleton 52. All 12 presentation-cluster bootstrap 95% intervals for the cost delta are strictly positive. Frozen NumPy model scoring overhead MLP about 0.64–1.69s, GNN 4.5–5.85s. This is exact fixed-descendant subtree work, not nested learned search or real Lean time. **Negative generalization evidence.** Earlier sampled-frontier gains should not be generalized to new theory families. Keep all result and failure data and the new family out of subsequent reported holdout tuning. The central use case remains certified reuse of existing Lean proofs, not claim of a novel general learned-search method.
