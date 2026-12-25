# Native exact baseline (new diverse finite CSP train/validation only)

Native C++17 GAC fixed point, exact same eager candidate enumeration and least canonical unresolved variable. All 304 roots, 2788 candidate transitions, 2055 survivors from 8 physical train/validation cohorts audited. Scalar local support score error ≤2.67e-15, pair correction exactly equal to independently stored score. Native grammar/scalar/pair work and actual constraint-table probe counts identical to Python reference on every root. Common verifier checks every terminal witness directly against all original allowed-row sets. No model or test labels accessed.

Fixed baseline modes: grammar; scalar log local tuple support; exact rational scalar product; pair-factor correction; bounded one-ply lookahead (`probe-pair`: all values of next canonical variable if domain≤4, parent depth≤2, max surviving child's exact pair score then survivor fraction/current pair; terminal first, dead last). Every speculative GAC call/table probe included, immediately propagated children cached and consumed only if that state is visited. No learned pruning or memoized global outcomes.

Validation static complete-frontier work: grammar8299, scalar8156, pair7610, oracle6060; lookahead uncharged7271 +1494 speculative unused filter calls =8765. Recursive work: grammar1925, scalar1895, pair1636, lookahead2146. Wall summed median of three shuffled runs incl setup .132/.159/.195/.292 seconds. Pair logical work −13.7%, but not wall speedup on this lightweight finite verifier. Training contains only79 informative regret pairs vs validation689, despite 240 vs64 roots; severe distribution shift.

Replay in this directory (no test directories read):

```sh
g++ -O3 -std=c++17 -shared -fPIC post_gac_features.cpp -o post_gac_features.so
g++ -O3 -std=c++17 -shared -fPIC compiled_pair_factor.cpp -o compiled_pair_factor_native.so
g++ -O3 -std=c++17 -shared -fPIC native_gac.cpp -o native_gac_impl.so
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python benchmark_native_diverse.py /path/diverse-finite-residual baselines.json --repeats 3
python benchmark_native_frontiers.py /path/diverse-finite-residual frontiers.json
```

Full shared reports retain per-presentation rows; this snapshot has aggregate evidence only, no raw test data, binaries or checkpoints.
