# Tarski E543 source-only ATP comparator

The sole mathematical input to each ATP query is the equation

`op(Y, op(Z, op(X, op(Y, Z)))) = X`.

Each target equation is expanded mechanically from the frozen synthesized term
candidate (zero, negation, addition) in `../synthesis/top_candidates.json`.
The parameter `a` (and `b` in independence queries) is an unconstrained
fresh constant in a CNF refutation, not an assumption about a chosen group
zero. Lean generalizes it as an arbitrary element of the carrier. Each
candidate has 10 queries: two identity laws, two inverse laws, commutativity,
associativity, recovery of the original subtraction, and independence of
zero/negation/addition from the auxiliary parameter.

No known Tarski proof, explanatory lemmas, source library, hints, or previous
proof discovery is passed to E. Each goal runs separately under the same
E `--auto --proof-object=1 --tstp-format --cpu-limit=10` budget. A positive
external proof requires exit code zero and an SZS proof/refutation status.
A genuine search timeout or unresolved search is UNKNOWN, while an execution
error (for example unsupported CLI flags) is TOOL_ERROR. Neither is evidence
of falsity. Unsupported replay is external-only when E proves the goal. An external proof-object status is not a Lean certificate.

For the first 3 frozen candidates we separately reconstruct the positive
unit equations reported by E, in their printed order, and invoke Lean
`grind only` at each step from earlier local facts (initially only the
source axiom). No external theorem is trusted. The resulting final
theorem also checks the actual original goal. Failed reconstruction is
kept as `PROVED_EXTERNAL`, not promoted. This simple reconstruction
is not a complete implementation of superposition/TSTP inference
replay. Direct Lean baseline is the identical goal and source axiom
with a single `grind only` and the same per-theorem heartbeat and
wall-clock resource bounds, without ATP-derived clues.
Only successful independently checked theorems are emitted into
`Generated.lean`; aggregate kernel recheck and axiom audit must pass.
`GeneratedCorrupt.lean` asserts a false Nat equality as a negative
checker control and must fail its proof, not merely its file parse.

## Local result

**Canonical rerun and provenance correction.** The exact frozen GitHub file
(commit `5c5ba4645d79fcdc80c1c76bf013db8370af27cf`) has SHA256
`a29764615b86c88f17cc3295d6270612fba2b63f84a517a12f54556ec12a2565`.
The original local file (hash below) was a reserialized copy: comparing the
parsed JSON proved equality of all 20 ordered objects, including candidate IDs,
operation ASTs and all metadata. A rerun with exact canonical bytes and the
axiom-free audit correction reproduced 200/200 E proofs, first-cohort 30/30 E
proofs, 12/30 independent Lean reconstructions and 13/30 direct Lean proofs.
All 12 aggregate declarations passed axiom audit; the corrupt control failed with
`Tactic decide proved that the proposition 0 = 1 is false`. The full external
rerun summed 0.9564 s E wall-time, maximum 0.0211 s. The subsequently added
TOOL_ERROR classification was separately regression-tested; the namespace-aware
audit was checked against all 12 actual aggregate lines. The original committed
reports below are retained as historical artifacts, not represented as canonical
rerun artifacts. The scratch computer went offline after the canonical rerun
completed but before its JSON outputs could be committed. Fresh CI outputs
should use the exact canonical byte hash above.


E 3.2.5, Lean 4.37.0; candidate file SHA256
`feff836e47fcf348a1035f49a756465389322ec8f215603d9dc9c0401c65624f`.
The full external-only cohort uses all 20 frozen candidates, 200
obligations. E produced a separate proof for **200/200**.
Sum of measured subprocess wall-times was 1.0969 s, maximum 0.0674 s
(rounding to 4 decimal places). Timings are device dependent and do
not establish speed superiority for any alternative solver.

For the first 3 candidates (30 obligations), all 30 E queries found
proofs; 12 independently replayed in Lean, 18 are external-only.
Direct Lean alone proved 13/30. The negative control fails because
`0 = 1` is false. The aggregate 12 independently checked declarations
use only propext, Classical.choice and Quot.sound. The
first-cohort proof transcripts, failures and precise goal statuses
are saved in the committed report and trace files. The full-cohort
external proof statuses are in `external_cohort.json`; rerunning the
first-cohort tool at `--limit 20` can attempt Lean reconstruction
for all (not done here).

These experiments are about automated rediscovery of a classical
construction. They do not establish mathematical novelty or an
advantage over standard E.

## Reproduce

From this directory, with Lean and E on PATH:

```bash
python3 run.py --candidates ../synthesis/top_candidates.json \
  --eprover eprover --lean lean --budget 10 --limit 3 --output-dir out
lean out/Generated.lean
lean out/GeneratedCorrupt.lean  # expected failure
python3 run_external_cohort.py --candidates ../synthesis/top_candidates.json \
  --eprover eprover --budget 10 --out external_cohort.json
```

Local E binary was Debian trixie amd64 package
`eprover_3.2.5+ds-1_amd64.deb` (official Debian HTTPS repository,
SHA256 `3646f4ff5703b1755d2242b9d1599be2da89719329a45a758459424d6b94fbaf`),
unpacked into temporary scratch together with the Debian picosat
library package (observed SHA256
`498b0a700d70ee5bdd28b28ce8a59c3753575670ba76d65dc62dc4d04029cd44`).
E package SHA was checked against Debian's published download page;
signed APT metadata was not independently checked. No system package
installation was made. The picosat package is `picosat_965-3_amd64.deb`. Pin both packages for reproducible
proof status; the older E 3.0.03 Ubuntu package failed the CLI preflight and must
not be interpreted as a scientific failure.

`local-report.json`, `Generated.lean`, `GeneratedCorrupt.lean` and
`trace_candidate*.json` are the recorded outputs of the first-cohort
run. The CLI writes fresh equivalents into the selected output dir.
