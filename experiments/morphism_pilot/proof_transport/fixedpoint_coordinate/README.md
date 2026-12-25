# Boolean-coordinate discovery → Knaster–Tarski fixed-point transfer

Source: the complete lattice of subsets of `Fin 5`, with Mathlib's standard OrderHom lfp/gfp theorems (pinned revision in source.json).

Target: 32 unnamed encoded states with an explicitly tabulated partial order, independently specified by upper-set masks. Both least and greatest fixed-point statements quantify over arbitrary monotone target self-operations, not a given finite table of a single operator. No chart is supplied in the source or target inputs.

The declared grammar includes all 64 affine parity bit functions on five raw bits (offset 0 or 1), and AND/OR of pairs of affine functions. Distinct by full truth table, this gives 1,304 coordinate functions. A candidate chart consists of five distinct functions, considered modulo permutation of source atoms. Each function must be monotone on every target order pair; this is a sound necessary condition and is checked before any chart is selected. Among the remaining 27 functions, exhaustive nonorder-pair search and the separately implemented bitset coverage search examine all 80,730 distinct five-function subsets. They agree on the unique chart modulo 5! permutations. All order and nonorder pairs are then checked directly.

The generated Lean file verifies that the **Boolean expressions themselves** agree with the evaluated map, proves the order correspondence and surjectivity/injectivity of the chart, constructs a monotone powerset operator from arbitrary monotone target f, proves agreement on encoded elements, and uses Mathlib OrderHom.map_lfp / lfp_le_fixed / map_gfp / le_gfp to transport fixed points back. The target theorem is not obtained by enumerating target operations.

Reproduce:
```sh
node /path/to/fixedpoint-coordinate-port/solve.mjs /tmp/fixedpoint-coordinate
lake env lean /tmp/fixedpoint-coordinate/GeneratedTransport.lean
```
Lean compilation is pending. The nominal grammar size is not a claim that trillions of charts were explicitly enumerated: the sound necessary monotonicity check eliminates all charts containing a nonmonotone coordinate. Both implementations enumerate the 80,730 survivors. This small planted-chart benchmark tests explicit operation discovery and a generic transport mechanism, not independently discovered new mathematics. The target result may alternatively be proved by constructing a complete-lattice structure directly. Do not feed generated proof or report (chart, code values, exact labels) into a model or use their contents as features. Source/target inputs and declared grammar are visible; mapping and proof are evaluator-only.
