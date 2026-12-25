# Clean replacement cancellation/right-factor transport experiment

Executed independently before the post-GAC residual architecture. Scope: compact word grammar, not unrestricted theorem discovery. Reproduction of the full standalone runner remains pending; this is the recorded measured result, not a claim that the runner is committed or CI-verified.

Training: 19 earlier regret source cases; 468 mixed survivor sibling groups; ≤32 rows/class/group by deterministic FNV-1a (case ID, postorder group ID, canonical map); 2428 actual train rows, 1714 unique 127-dimensional features. Independent heldout: cancellation C1–C6 bounds 2/3 and ternary right-factor transport T1–T4 bound 3, all 16 predeclared cases. Full Cartesian oracle verified 16 positive instances (solution counts [16,48,16,32,16,32,4,6,8,16,4,4,32,2560,472,256]). No post-label exclusions. Canonical whole-presentation and individual-axiom fingerprints against 309 prior instances normalized signature-preserving symbol permutations, operation argument permutations, alpha-renaming, equality orientation, axiom order; zero collisions. Actual feature overlap between 2428 train and 12736 heldout rows is zero (11241 unique test). This is syntactic and feature separation, not proof of non-equivalence in all mathematical theories. T3 transformed training-solution orbit intersects 8/472 maps; all nine T3 model winners are outside that orbit (f=g=xy, t=xy^-1z or opposite, familiar heap-type map). All cancellation cases have zero transformed train-solution overlap.

Shared exact necessary per-law exponent-support filter, same grammar, MRV → pending degree → lex, cap4096, fixed word-ordinal ties. Ranker same 24-hidden MLP, three training seeds, 16 full Adam steps; no heldout fitting. Both repeated runs found all16 for all methods. Total visited nodes:

| Ranking | Seed17 | Seed71 | Seed271 |
|---|---:|---:|---:|
| Short | 766 | 766 | 766 |
| Symbolic | 5444 | 5444 | 5444 |
| BCE | 287 | 287 | 271 |
| Pair | 370 | 563 | 342 |
| Regret | 298 | 516 | 399 |
| Oracle diagnostic | 64 | 64 | 64 |

T3 alone short625 vs BCE6/7/5, pair4/122/4, regret6/122/4. Removing T3, short141 vs BCE281/280/266. The apparent benefit is concentrated in one case, not a robust cross-case effect. Wall milliseconds first run short135/87/97 vs BCE230/119/108, second short134/81/99 vs BCE177/112/116; all learned methods slower than short in all six comparisons. Independent source generation was executed but full runner not materialized in repo; these figures are recorded for transparency and should be independently rerun before any publication.

Conclusion: genuine one-case node-saving candidate without detected direct syntactic/feature leakage; no proven wall-clock speedup or broad superiority. Heldout contains no unsatisfiable test, domain is related finite grammar. Do not tune new model to this heldout.
