# Two prospective post-GAC residual benchmarks

Prior 40-root relational test remains frozen and excluded from training. Fixtures and exact solver labels generated independently of model weights, with split families specified in generator source. No raw graph dataset committed. Reproduce using Python 3 + NumPy:

```sh
python matched-selector-residual.py /tmp/matched-selector
python residual-switch-suite/generate.py /tmp/switch-suite
```

For stronger baseline diagnostic, generate the second data directory adjacent to the script (e.g. residual-switch-suite/data), then `python residual-switch-suite/audit_strong.py residual-switch-suite/data`. It implements exact min-fill Boolean bucket elimination with witness reconstruction, plus affine Gaussian checks.

Matched selector is intentionally label-conditioned pairing of SAT and UNSAT components of matching local profiles. The 120 gate roots are all exact symbolic slack ties; train 60, validation 30, test 30 different relation families. No universal semantic non-equivalence claim. Shared selector construction is a synthetic stress test, not naturally sampled theorem search.

Independent switch suite has 68 cases, 272 gate branches and 97,276,192 exhaustive assignments cross-checked against GAC DFS. All gate choices and structurally reached children are included (including empty); no label-conditioned retention. Train Boolean XOR/NAND, validation affine q3, held-out nonfunctional q4 and non-group q5 Latin constraints. Root and depth-one symbolic PC ranking leaves substantial fixed-subtree cost headroom (~35.7% in aggregate), but exact bucket elimination on the same gate order is ~65x faster than local GAC DFS on heldout roots. These timing numbers are diagnostic, not a model comparison. Any claim of speedup must include competitive structure-aware exact baselines and full end-to-end timings. The learner gets residual domains and allowed tables, never exact labels or descendant costs as input. Train and validation only before freezing; use test once and do not tune.

The summaries correspond to generators, not neural model performance. Do not infer general Lean theorem search speed, proof of general theory morphisms, or novelty from either finite benchmark.
