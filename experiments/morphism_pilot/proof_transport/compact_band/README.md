# Analytic chart discovery: compact box → polynomial and rational bands

The source theorem is compact image, `IsCompact.image`, with the compact unit box proved using `isCompact_Icc.prod`. Two independent target contexts specify a nonlinear real band by inequalities: x between 0 and 1, and D(x)y - P(x) between 0 and 1. One D is constant, one nonconstant positive polynomial. The visible JSON input does not provide any mapping. The theorem to transfer is compactness of the entire band.

Candidate maps have x-coordinate either a or 1-a, and y-coordinate (±b+Q(a))/D(x-coordinate), Q of degree ≤3 with four coefficients in [-3,3]. For each candidate, residual after substitution is ±b plus a polynomial of degree ≤3. Three rational a tests at endpoints and midpoint are a sound local necessary condition. Four distinct rational a values determine whether the remaining cubic residual equals the required zero/one shift. A nonzero residual gives an explicit point of the source box that maps outside the target band by choosing a suitable b endpoint. This is exact candidate semantics over the reals, not a heuristic sample-only label. Across the two contexts: 19,208 complete maps, 8 valid image charts, 12 hard negatives surviving the local test, and 19,188 easy negatives. Labels negative refer to failure to map the source box into the target, not false compactness.

For valid candidates generated Lean proves the residual identity, an inverse identity, equality of the image with the entire band, and continuity of the polynomial/rational map. It then invokes the source compact-image theorem explicitly. Negative files contain concrete rational refutations. Stock baseline separately proves compactness directly using a containing compact box, closedness of the defining inequalities, and real polynomial bounds. This is not a finite table theorem and exercises topology, arithmetic, field_simp, and continuity. The exact candidate feasibility filter remains a strong symbolic baseline; positive proof costs and stock proof heartbeats can be compared honestly.

Reproduce from a Lean project pinned to mathlib revision in source.json:

```sh
node /path/to/compact-band-port/generate.mjs /tmp/compact-band
node /path/to/compact-band-port/verify.mjs /tmp/compact-band
```

This checks 26 evaluator-only Lean files, including all 8 positive charts, all 12 hard negatives, four easy-negative controls, and both stock baselines. All are independent files; theorem declarations report deterministic Mathlib user-facing heartbeat counts (internal raw/1000, not directly comparable to raw Meta candidate actions). A compile failure or timeout remains UNKNOWN. Keep generated proofs, evaluator manifest/labels, reports, and logs out of the model inputs. The source and target definitions and grammar plus separated candidate inputs are visible. Lean compilation is pending.
