# Stable backend-only optimization (finite matched-selector diagnostic)

The 131-dimensional post-GAC features and frozen six 24-hidden-unit MLP checkpoints remain unchanged. Exact C++17 local table scan replaces Python/Numpy feature statistics; scalar symbolic has its own compiled local-support sum, so it gets the same optimization. Exact GAC, least-canonical unresolved variable, eager filtering, leaf verification, and DFS cost all stay unchanged. `--stable` resolves scores rounded to 12 decimal places by ascending original candidate. The same canonical rule is applied to both Python and compiled execution to remove machine-epsilon tie noise; it was not chosen by optimizing outcomes.

825 train/validation states: max feature/priority absolute discrepancy 2.67e-15, tolerance absolute 1e-11 / relative 1e-12. Warm feature timing median 20.36 s Python vs 0.110 s C++ over 825 states, ~185x (concurrent machine; feature-only, excludes compilation). Three shuffled repeated end-to-end runs on previously observed 30 finite exact-one-of-three diagnostic roots: residual seed71 318 logical work both Python and C++, median total time including setup 0.6442 s -> 0.1038 s; ranking 0.5526 s -> 0.01034 s. Compiled symbolic 351 work / 0.1015 s; grammar 360 / 0.09584 s. Thus overhead is largely eliminated; no speedup over optimized scalar or grammar established. All six model backends agree on exact per-presentation work under the stable tie rule. The stronger pair comparator is separate, not included in this engineering snapshot. No new held-out generalization or Lean runtime claim. Timing includes parsing local tables into backend per presentation, but not one-time dynamic library build or checkpoint deserialization. GPU not used.

Exact replay from this directory (requires Python 3, NumPy/SciPy, C++17 compiler and the independently generated matched-selector corpus plus frozen checkpoints):

```sh
g++ -O3 -std=c++17 -shared -fPIC post_gac_features.cpp -o post_gac_features.so
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python -m unittest -v test_post_gac_residual
python benchmark_compiled_features.py /path/to/matched-selector-residual parity.json --repeats 3
python benchmark_compiled_runtime.py /path/to/matched-selector-residual runtime.json --stable --compare-python --repeats 3
```

The corpus directory must contain `RESIDUAL_MANIFEST.json`, `residual-frontiers.jsonl.gz`, `models/*.npz`, and `frozen-test-results.json` from the preceding frozen evaluation. The result JSON records exact backend hash and checkpoint hashes, plus per-run aggregate counts and timing. Detailed local full report retains every presentation; this snapshot intentionally excludes raw corpus and binaries.
