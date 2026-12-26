# Safe pre-action ranking experiments

Reproducible snapshot of branch `research/lazy-preaction-safe-v1` at `1b14ad4580e7b748155abd3c118b925841eac1f1`. The original 3-mode runner remains unchanged. This snapshot includes strict and typed-priority variants, expanded sibling ranker, and candidate-local features with deterministic comparison. Workflow snapshots pin artifact digests and exact execution commands; to replay, set P to this subdirectory and use original lean-package directory. Mode 4 is learned typed-choice residual; mode 5 in the candidate renderer is deterministic exact-side match. No results are used to tune the frozen diagnostic cohorts.

See `LAZY_PREACTION_SIBLING12_RESULTS.json` and [CI 51899201090](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51899201090). No general neural advantage established.
