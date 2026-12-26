# Bounded constraint interpretation: endofunction monoid

This is a scoped known-map recovery experiment, independent of the existing rack-word pilot. It is not a new mathematical theorem, blind human discovery, general Lean theory extraction, or evidence that neural search helps.

Given an abstract monoid presentation and the pure simply typed lambda calculus over an abstract type `X`, with `Unit` as a degeneracy control, enumerate candidate carriers and operation terms without giving the model composition or identity operations. The grammar is all beta-normal, eta-long terms within the declared integer bounds: type size at most 3 (base types and arrow), identity term size at most 4, binary operation term size at most 8. Functions and applications count as syntax nodes, as do variables and the unit constructor. There is no recursive term generation, quotient or external operation library. Candidate checking uses normalization by evaluation and the uniqueness of unit for the three source monoid equations. Non-normal-form-certifiable candidates are not asserted to be impossible in a broader model class.

`run.py` compares full checking with short-circuit constraint evaluation on the identical candidate pool (law evaluation counts, not timing). Accepted candidates are deduplicated by beta/eta/unit normal form. It writes and hashes a frozen manifest before importing `evaluate.py`, which independently checks which frozen models match the held-out target operation specification and emits proof transport from the generic source power-add theorem to function iteration. The evaluator's target expression is not accessed by synthesis. This separation is algorithmic; the developer knows the classical construction. It does not assert blind discovery with respect to human knowledge or pretraining.

## Reproduce

From this directory, with Python 3 and Lean 4.37.0:

```sh
python3 run.py
lean Positive.lean
if lean corrupt.lean; then exit 1; fi
```

Generated files are `frozen_maps.json`, `report.json`, `Positive.lean`, and `corrupt.lean`. The positive result checks each deduplicated interpretation and an actual target theorem, using only Lean core. The corrupted operation has a false right-identity law and is expected to be rejected. `--stdout` prints the deterministic report without writing generated files.

Observed from the local Python and fresh Lean 4.37.0 stdin replay: 41 candidate pairs, 123 exhaustive versus 114 short-circuit law checks (for the nontrivial `X → X` carrier alone, 21 vs 12), 36 raw normalized-law successes, and 5 deduplicated models. Three are subsingleton degeneracy controls; the remaining two are composition and opposite composition. The frozen manifest SHA-256 is `4ebab6665eef555d5c871b7766da58543751101c3064678e35a264baeaa8182c`. Model 1 matches the target operation specification and transports the power-add theorem. Lean checked all five model definitions, `pow_add`, `bridge1`, and `transported1`; only `pow_add` and `transported1` use `propext`, others require no axioms. The corrupt control failed as intended. No timing advantage, Canonical comparison, or broad theory-morphism claim is established.
