# DFA → labeled rewriting theorem transport

## Inputs available to a search system

- `source.json` and `Source.lean`: seven-state, four-letter automaton, using the existing Mathlib theorem `DFA.evalFrom_split`.
- `target.json` and `Target.lean`: seven-vertex, five-label directed rewriting relation. A trace is an inductively defined relation, not DFA evaluation. The abstract target SplitStatement and PumpStatement are visible. No correspondence is present in these input files.
- This is a fixed planted positive correspondence benchmark, not an organically discovered new mathematics theorem or a held-out test of research novelty.

## Search and certificates

Run `node solve.mjs` to enumerate all bijections of vertices to states and all functions from target labels to source letters. There are 5,160,960 complete candidates. Exhaustive enumeration of complete candidates and factorization over independent alphabet images identify the same unique witness. Factoring reduces primitive transition checks, although this small JavaScript example does not show wall-clock advantage.

The certificate verifies the complete edge relation equivalence against the mapped DFA, then proves a general bridge for arbitrarily long inductive traces. The transported split is obtained by a call to Mathlib's `DFA.evalFrom_split`, rather than proving the target statement independently. The final pumping theorem uses composition and repeats the nonempty middle block any number of times.

From a Lean project pinned to mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, run:

```sh
node /path/to/dfa-rewrite-port/solve.mjs
lake env lean /path/to/dfa-rewrite-port/GeneratedTransport.lean
```

Lean typechecking remains pending. The exact JS oracle establishes mapping laws, not a Lean theorem-check result.

Do not expose `GeneratedTransport.lean` or `report.json` (which includes the witness) to a model or use their contents as features. They are evaluator artifacts. The source and target definitions and finite map grammar may be used. No theorem proof body should enter the learned graph. A future benchmark should add semantically different target presentations and independently sourced cases, evaluate exact search budgets with and without learned ordering, and distinguish syntactic bridge existence within the finite grammar from broader theorem provability.
