# Tarski543 direct Lean baseline

This is an independent bounded proof-search baseline over the frozen candidate cohort. It uses only core Lean 4.37.0, an arbitrary type, a binary operation, and the supplied axiom `∀ x y z, x = op y (op z (op x (op y z)))`. Candidate terms come from the separate synthesis phase's JSON; this code never opens hidden reference proofs, imports Tarski543, or inserts a known bridge.

For each candidate, anchor `a : A` is a local arbitrary inhabitant. Generate ten obligations: anchor independence of zero, negation and addition; left/right identities; left/right inverse; associativity; commutativity; and recovery `op x y = add x (neg y)`. Each proof attempt is isolated in a fresh Lean process, with `rfl`, `simp only [h]` and `grind` as fixed tactics, 50,000 heartbeats and a 10-second wall limit by default. Previous successful obligations are deliberately not available during search. Thus this is a direct tactic baseline, not a lemma-learning or equational superposition solver.

A timeout or failure to prove is **UNKNOWN**, not a mathematical counterexample. Every accepted proof must compile and have no axioms beyond Lean's standard three; accepted declarations are rerun in a combined fresh positive file before reporting. A candidate is marked complete only if all ten obligations independently compile; its group presentation is then constructed and kernel-checked too. The source sanity theorem is only a pipeline control. The corrupt control is a false concrete Bool identity, checked by `decide`, and must fail.

## Run

From this directory:

```sh
python3 run.py ../synthesis/top_candidates.json --lean lean
lean positive.lean
if lean corrupt.lean; then exit 1; fi
```

By default the whole frozen cohort is tested. `--jobs` controls independent process concurrency; `--candidate-limit` is for explicitly scoped smoke tests. `--heartbeats` and `--timeout` change the recorded budget. `--out` selects output directory.

Output `baseline_report.json` includes the exact input hash, Lean version, search budgets, all named obligations and outcomes, explicit target-complete flag, audited declaration inventory, and corrupt diagnostic. Generated `positive.lean` contains only verified theorem declarations, with `#print axioms`, plus input-only sanity and any complete compiled models. `corrupt.lean` is expected to fail with a false proposition.

## Generic law closure (separate method)

After the direct baseline has produced its verified declarations:

```sh
python3 close.py ../synthesis/top_candidates.json --lean lean
lean closure.lean
```

This applies only general monoid/group and operation-recovery implications uniformly to every candidate's already certified laws. It does not add a Tarski-specific identity or inspect a reference proof. Produces `closure.lean` and `closure_report.json`, with raw versus closed counts and complete candidate/model lists. The raw report is never overwritten. See [RESULTS.md](RESULTS.md) for the actual local replay results.
