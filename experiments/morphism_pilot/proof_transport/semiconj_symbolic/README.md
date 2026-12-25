# Integer polynomial semiconjugacy → iteration transport

The existing source theorem is `Function.Semiconj.iterate_right`, in mathlib pinned by source.json. The visible source scalar maps and target bivariate dynamical systems are separate inputs (`sources-input.json`, `targets-input.json`); the bootstrap context file joins them by case ID for generation. Target maps are expanded polynomial coefficient tables. No hidden conjugating chart is supplied. These are eight fixed planted mathematical examples, including nonlinear and linear scalar dynamics, not an organic novelty benchmark.

The declared grammar contains all nonconstant integer polynomials a*x + P(y), degree P≤4, coefficients in {-2,-1,0,1,2}. Across eight contexts this is 124,960 maps. First a sound local necessary test on the 3×3 grid {-1,0,1}² rejects candidates with an explicit integer counterexample. Every local survivor is checked by exact BigInt polynomial coefficient comparison of g(F)=G(g). A separate 3×9 separating grid (maximum x degree 2, y degree 8) establishes exact agreement for every local survivor. The 1,255 surviving complete candidates contain 239 positive charts and 1,016 hard negatives. Negative means the declared semiconjugacy fails, not that there is no chart in another grammar or that the transported theorem is false.

`candidate-inputs.jsonl` contains only case/coefficients/partial assignment IDs and the known local-test survivor bit; use with visible source and target polynomials. `evaluator-labels.jsonl` contains label, exact residual, counterexample and optional certificate filename. **Never** feed evaluator labels, candidate residuals, generated certificates, report totals or proof logs to the model. Split by entire case, not individual rows, to avoid context leakage. The kernel verification sample is deterministic label-stratification by case/ID hash (three positive, three hard-negative and one easy-negative examples if available), not a population test.

Reproduce from a project pinned to mathlib revision in source.json:

```sh
node /path/to/semiconj-symbolic-port/generate.mjs /tmp/semiconj
node /path/to/semiconj-symbolic-port/verify.mjs /tmp/semiconj
```

This generates and independently checks 48 sample certificate files (universal symbolic semiconjugacy and arbitrary iterate transport for positives, exact integer witness refutations for negatives), plus a separate stock induction+ring proof file for each positive sample. The stock proof is conditioned on the same candidate chart, making its per-file cost comparison honest. Unknown compiler failures or timeouts cause verification failure instead of becoming negative labels. Lean compilation remains pending. The exact local-and-polynomial method is a strong symbolic feasibility competitor; there is no claim of ML advantage merely from having more hard negatives.

For complete sibling ranking rather than complete-map classification, run:

```sh
node /path/to/semiconj-symbolic-port/frontiers.mjs /tmp/semiconj
```

This emits separated `frontier-inputs.jsonl`, `frontier-evaluator-labels.jsonl`, and `frontier-evaluator-groups.jsonl`. A partial child is positive iff at least one exact valid complete chart extends it. All complete maps have been enumerated, so each included sibling group is complete; absent children have no survivor of the sound local necessary filter. The input file contains only case, prefix and candidate, not any exact label, residual or completion count. Use case-wise group splits.

Each theorem proof is wrapped in Mathlib's `#count_heartbeats in` command, which measures elaboration work independently of import startup. Verification records the reported heartbeat counts and per-file wall time. Compare one-step bridge and transport combined against stock induction on identical charts, rather than interpreting process startup variation as proof cost.

Optional leakage-free syntax baseline: run `syntax-cost-features.mjs /tmp/semiconj` after frontier generation. It emits per-candidate upper/lower expansion-work estimates using only visible source/target monomial counts and assigned coefficient syntax. No evaluator label, residual, proof or completion count is accessed. Compare learned heartbeat ranking against this deterministic baseline as well as a simple fixed proof-template order.
