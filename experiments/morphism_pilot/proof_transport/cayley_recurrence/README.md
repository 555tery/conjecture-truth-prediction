# Cayley–Hamilton → arbitrary-step recurrence of independent pair dynamics

Source: 2×2 rational matrix dynamics and the existing Mathlib Cayley–Hamilton theorem. The generic source lemma derives the homogeneous second-order state recurrence using `Matrix.aeval_self_charpoly`, `Matrix.charpoly_fin_two` and `Matrix.mulVec_mulVec`. Target: independently encoded linear pair update functions and a theorem over every initial state and every n. Four source/target contexts (Fibonacci, Jordan, rotation, distinct real spectrum) are specified as literal matrices, without a correspondence.

Candidate chart P is any integer 2×2 matrix with entries in [-3,3]. It is admissible exactly if det P ≠ 0 and P*A=M*P. The exact feasibility oracle is elementary integer arithmetic; it is deliberately not the objective of a learned ranker here. The cost objective is checking one of many **admissible** interpretations using real Lean polynomial/linear arithmetic, proving universal injectivity/intertwining/linearity, transporting the source recurrence and deriving arbitrary-n target law. Candidate formulas have variable sparsity, coefficient magnitudes, and arithmetic proof obligations. There are 86 valid maps (36/30/8/12) across 9,604 complete candidates, with 1,156 singular candidates and the remaining nonintertwining candidates exact-refuted in grammar.

Every valid chart is included for independent cost measurement; two nonintertwining controls and two singular controls per context have concrete refutations. Stock baseline proves the target recurrence directly by coordinate arithmetic. The source generic Cayley–Hamilton proof should be compiled once as the source context; command-wrapped heartbeat costs measure only candidate, transport, or stock declarations. Per-file wall time is cold and includes source/import overhead. Compare admissible-chart rankers to fixed order and sparse coefficient syntax (nonzero entries/L1/max) on truly independent held-out contexts; this four-context fixture is exploratory and does not establish ML advantage.

Run from Lean project pinned to mathlib revision in source.json:

```sh
node /path/to/cayley-recurrence-port/generate.mjs /tmp/cayley
lake env lean /tmp/cayley/GeneralMatrixSource.lean
node /path/to/cayley-recurrence-port/verify.mjs /tmp/cayley
```

106 independent files (86 transfer, 16 negative controls, 4 stock) are generated; #count_heartbeats measures user-facing floor(raw/1000). The complete candidate-input file contains only visible chart/syntax and context IDs; evaluator labels, witness tuples, generated proofs/manifest and CI timing must never enter model inputs. Unknown compile/time-out statuses do not imply false. Source and target context definitions deliberately separate implied theorem from hidden chart. Lean compilation is pending.
