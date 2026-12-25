# Exact bounded theory-interpretation pilot

First implementation of the symbolic half of the research architecture, not a neural model or general Lean theory extractor.

## Run

```sh
node demo.mjs
node test.mjs
node generate_lean.mjs > MorphismPilot.lean
lake exe cache get
lake build
```

Run in this directory. Node has no package dependencies. Lean/Mathlib are pinned in the package configuration; the generated Lean code imports only the group tactic.

## Problem and guarantees

Input: an arbitrary finite single-sorted, positive-arity equational signature and a list of equations with explicit variable counts. The target is the equational theory of groups or abelian groups. A candidate maps each operation to a reduced word in its argument variables and inverses, of length at most 3 by default; each argument must occur in the reduced word. This explicit grammar excludes projections and constant words but does not guarantee faithful or injective interpretations. The carrier is fixed, not synthesized.

The solver recursively translates each source equation. Equality as reduced free-group words decides universal group identities exactly: if the words differ, the free group on the variables is a countermodel. For the abelian case, the corresponding free abelian group normal form is the exponent vector. The result is not sampling. All candidates in this bounded grammar are considered, except subtrees ruled out by already translated equations. This is completeness only for this specified single-sorted equational class, not general Lean proof search.

`solve(theory, options)` supports partial fixed mappings, lexicographic and minimum-domain/constraint-degree ordering, and a scalar `score(mapping)` used only for priority. All states are given exact bounded existence labels after the full traversal. Negative labels mean no admissible extension in this grammar, not a global impossibility theorem.

## First execution (2026-12-25)

Node 24.24.0, Dot cloud computer. The test suite compared both orderings (with a scalar scoring callback) against unpruned exhaustive enumeration on four source presentations and both targets; it also checked exact visited-state labels, fixed candidates, renaming and error handling. All assertions passed.

| Source / target | Candidate words per binary symbol | Accepted maps | Visited nodes | Positive / negative visited states |
|---|---:|---:|---:|---:|
| Rack / group | 40 | 3 | 161 | 7 / 154 |
| Quandle / group | 40 | 3 | 161 | 7 / 154 |
| Semigroup / group | 40 | 2 | 41 | 3 / 38 |
| Commutative semigroup / group | 40 | 0 | 41 | 0 / 41 |
| Commutative semigroup / abelian group | 12 | 1 | 13 | 2 / 11 |

Rack: 1,600 full candidate pairs before constraints. Recovered actions are x⁻¹yx, xy⁻¹x (the core operation), and xyx⁻¹, with their respective left inverses. All are known constructions, not mathematically novel discoveries. Semigroup: multiplication and opposite multiplication. The negative commutative-semigroup instance is scoped to the grammar.

The generated Lean file constructs a rack presentation over an arbitrary group for each recovered pair, discharges the axioms using Mathlib's `group` tactic, and proves three translated four-variable identities by calling the same generic source theorem `rackNested`. `#print axioms` exposes dependencies. The generator and deterministic test suite ran locally; Lean compilation then passed in [GitHub Actions](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51740978692). All three transported declarations depend only on `propext`; no `sorryAx`. This establishes those three transfers, not an ATP speedup.

## Learned ordering

[First neural A/B experiment](NEURAL_AB_2026-12-25.md): seeded 127-feature MLP, 62 grouped cases, exact solution-set parity, fewer search nodes than MRV but no elapsed-time advantage. Run `node learning_test.mjs` and `node benchmark.mjs`.

## Next

Extract elaborated Lean declaration graphs, generalize the target grammar beyond group words, and produce family-disjoint training/calibration/test data. Add an existence-ranking model without learned pruning. Compare runtime, verified bridge yield and actual goal closure to both the same unlearned solver and built-in Lean tactics. The current five small examples are smoke tests, not an ML dataset or held-out ATP benchmark.
