# Frozen sibling ranking pilot — seed 17

[GitHub Actions run 51750852896](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51750852896), commit 765aa8f6027cbefe8b615cd995b0a4f3eccb51d9. All twelve jobs successful. Two predeclared broad-family-disjoint policies; pooled MLP (0 layers) and typed message-passing GNN (3 layers), three objectives; all candidates use same exact local filter and split-specific train-only normalization. Model outputs scalar abstract priority only. Single seed, not a claim of robustness. Outputs selected on validation MRR, then pair AUC. All per-policy/architecture initial weights and normalization identical across objectives. Complete-survivor groups reported separately; original heldout unmodified. Checkpoints, all report/predictions available as CI artifacts.

## All observed mixed groups

| Holdout | Model/loss | MRR | Hit@1 | Pair AUC |
|---|---|---:|---:|---:|
| composition/product (1244 groups) | domain | .8078 | .6407 | .5593 |
| | symbolic | .7448 | .5523 | .4818 |
| | MLP BCE | .9001 | .8063 | .7622 |
| | MLP pair | .9015 | .8087 | .7678 |
| | MLP list | .9010 | .8079 | .7732 |
| | GNN BCE | .9165 | .8376 | .8147 |
| | GNN pair | .9159 | .8360 | .7989 |
| | GNN list | .8998 | .8071 | .7712 |
| semiring (693 groups) | domain | .6830 | .4416 | .3857 |
| | symbolic | .7114 | .5051 | .5324 |
| | MLP BCE | .9461 | .9004 | .8616 |
| | MLP pair | .9476 | .9033 | .8592 |
| | MLP list | .9476 | .9033 | .8580 |
| | GNN BCE | .9488 | .9062 | .8623 |
| | GNN pair | .9695 | .9408 | .9337 |
| | GNN list | .9603 | .9278 | .8745 |

## Complete observed survivor-domain groups only (critical)

| Holdout | groups | domain MRR / hit@1 | symbolic MRR / hit@1 | GNN pair MRR / hit@1 |
|---|---:|---|---|---|
| composition/product | 178 | .8090 / .6236 | **.8497 / .7191** | .8174 / .6461 |
| semiring | 25 | .8400 / .6800 | **.9400 / .8800** | .9000 / .8000 |

On complete groups the strong symbolic ranking is superior to pairwise GNN on MRR and top1 in both policies. Complete groups are smaller and differently distributed, not an i.i.d. sample. Sampled mixed groups produce substantial observed gains for all models, which do **not** establish actual exhaustive solver acceleration. Best MLP pairwise batched per graph time .0607 ms on semiring vs GNN .247 ms; composition .0741 vs .2269 ms. Full report JSON includes all complete subsets, first-rank, mean failed checks, timing and verified artifact IDs. Next require newly selected complete hard frontiers and actual solver A/B, independent of these test observations. No tuning on holdout.
