# Closed declaration graph adapter

The input is the anonymous `lean-expr-dag-v1` emitted by `real_mathlib/ExtractGraph.lean`. The output is `lean-obligation-closed-declaration-v2`. It has typed directed edge roles (ordered application, binder type/body, reference to a bound variable or universe parameter, constant declaration, projection, and declaration type). An occurrence is keyed by its binder and universe environments, so identical de Bruijn indices in different scopes do not collapse into one variable.

Declaration names and raw identifiers are not model features. Definition values are allowed only when explicitly exported as definitions; theorem proof values are rejected. String literals are redacted; natural literals are retained. This is a representation prototype, not a certified Lean type reconstruction or trained scorer. Open goals, metavariable assignments, local contexts, candidate mapping actions, and their constraint links remain to be implemented.

`node test-declaration-dag.mjs` checks 100 structural alias permutations, distinct binder/universe references and guard rejection on a synthetic fixture. It does not establish model performance or test a real theorem. No held-out Jespers information or outcomes enter this test.
