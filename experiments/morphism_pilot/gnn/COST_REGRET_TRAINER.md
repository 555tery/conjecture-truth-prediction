# Paired cost-regret training (separate trainer)

`cost_regret_ranker.py` leaves the frozen binary sibling trainer untouched. It learns a scalar priority in [0,1] via the existing graph ranker; the score is not a calibrated probability or pruning certificate.

## Frozen comparison
- Authoritative nonzero preference pairs come **only** from the chosen policy's train-regret sidecar. The loader independently checks every pair's membership, h/c, Δ, preference, weight and complete-domain flag against the state-cost and frontier sidecars, and rejects missing, extra, duplicate or held-out pairs.
- Both objectives use identical eligible groups, graph children and nonzero preference pairs, including all-positive groups with differently priced successful branches.
- Unweighted: group mean of `softplus(logit_other − logit_preferred)`.
- Cost-regret: same terms weighted by `log1p(abs(Δ))`, normalized by weight sum within each group. Average group losses with equal group weight.
- Fresh initialization with identical seed, actual unique training graphs for normalization, same deterministic epoch batch ordering. The paired run asserts initial-weight, normalization and every epoch batch-order hash equality.
- Fixed epoch count; all model training finishes before validation/test inference. No held-out checkpoint selection or hyperparameter tuning. Original and strict fresh policies remain separate. Use fresh training, not a loaded checkpoint.
- Cost labels are eligible-row evaluator/training metadata only, never graph feature channels. Graph features come from the original verified graphs.

Validation/test report separately positive-vs-negative and positive-vs-positive (unequal cost only) concordance, macro raw-regret fraction and observed sequential first-witness/failed work, plus family and full surviving domain vs sampled subsets. Work is deterministic fixed-descendant-policy units; it is not wall-clock and does not imply optimal search. Ties in scores count half in concordance; actual ranking breaks score ties by candidate index.

## CLI (original, default paired)
```sh
python -m unittest -v test_cost_regret_ranker
python cost_regret_ranker.py \
  --frontiers merged-manifests/sibling-frontiers.jsonl.gz \
  --state-costs merged-manifests/state-baseline-costs.jsonl.gz \
  --train-regret merged-manifests/regret-train-original.jsonl.gz \
  --symbolic-scores merged-manifests/symbolic-priorities.jsonl.gz \
  --graphs equational-graphs.jsonl.gz --policy original \
  --objective both --layers 3 --hidden 32 --epochs 16 --seed 17 --output cost-regret-original-17
```
For `fresh-expanded-strict`, replace policy and train-regret sidecar with fresh-expanded-strict and supply all 3 graph files via repeated `--graphs`. Optional `--require-complete` applies identical full surviving domain eligibility to both objectives. `--audit-only` skips graph loading, Torch and training. `--objective unweighted` or `log-regret` can run a single predeclared arm, but default paired execution checks data/model control hashes.

## Verified audit-only counts
| Policy/split | Informative groups | Unique graph states | PN pairs | PP pairs |
|---|---:|---:|---:|---:|
| original train | 424 | 1,783 | 1,740 | 260 |
| original validation | 509 | 3,232 | 4,222 | 490 |
| original test | 732 | 3,714 | 5,101 | 770 |
| fresh-expanded-strict train | 1,464 | 5,841 | 6,018 | 959 |
| fresh-expanded-strict validation | 424 | 1,783 | 1,740 | 260 |
| fresh-expanded-strict test | 732 | 3,714 | 5,101 | 770 |

The full corpus size 84,825 is **not** the number of training graph states for these objectives. Audit-only reports verified train sidecar identities and family/presentation/state/broad-group separation. Four local Python tests passed and the Torch loss/gradient test is CI-ready (local Torch unavailable). No model training was launched in implementing this module.
