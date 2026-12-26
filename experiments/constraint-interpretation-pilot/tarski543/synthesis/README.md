# Tarski equation 543 — bounded finite-model synthesis

Scope: candidate generation only. No known subtraction formula, ETP proof, or theorem about Tarski algebras is imported. The source is one arbitrary binary operation with
`x = op y (op z (op x (op y z)))`
and a nonempty carrier. The target is an abelian group on the same carrier, expressed by unknown zero, inverse and addition terms, with a separate recovery equation identifying the original binary operation with subtraction. The recovery equation is evaluated **after** the group laws, not imposed during term generation.

## Exact finite models

The source law says L_y ∘ L_z ∘ R_{op(y,z)} = id for every y,z, where L_y(x)=op(y,x), R_c(x)=op(x,c). On a finite nonempty set each factor of a composition equal to the identity is bijective. Therefore every L_y is bijective, and op(y,z) ranges over every c as z varies; each R_c is bijective too. Thus every finite source model has a Latin-square table. Enumerate all row/column-compatible tables by constraint propagation, then test the exact input axiom at every x,y,z. The full brute-force table enumeration is separately performed for sizes 2 and 3 and must agree exactly with the Latin-square filter. This argument is about finite models only; it is not used as a claim about arbitrary infinite algebras.

Latin-square totals for n=2,3,4,5 are 2,12,576,161280; exact source models (labeled tables) are 2,3,16,30 respectively, recorded in models.json. The trivial n=1 model would not exclude any candidate and is omitted.

## Synthesis and fair baseline

Enumerate every binary tree in the fixed grammar up to three occurrences of op **per term**:
- zero allowed leaf a;
- inverse allowed leaves a,x;
- addition allowed leaves a,x,y.

The parameter a is an arbitrary element of the carrier. Each term receives a finite signature comprising its values on **all** listed labeled tables and every variable assignment. Signature classes are computed compositionally; terms in the same class may differ on larger or infinite models. Reject terms whose values depend on a in any tested table (parameter independence is a universal Lean obligation, not a proven fact here). For the surviving class triples, test left/right identity, left/right inverse, commutativity and associativity pointwise on every table; separately test op(x,y)=add(x,neg(y)). The finite group test prevents trivial operation collapse on these nontrivial carriers; the projection control is rejected. Expand the surviving finite signature classes back into all syntactic triples. Compare with all independent **syntactic** triples using the same cached signatures, same source models, same grammar, and same validator. This baseline does not gratuitously recompute the finite term denotations, so only the class-equivalence pruning benefit is counted. No source-specific addition/inverse expression is inserted as a seed.

The raw product is 432,378 syntactic triples. After shared parameter-independence filtering, 26,040 syntactic triples become 115 class triples. Class search checks 8,570 group equations versus 1,350,800 for syntactic checking (1,041 vs 149,904 extra recovery equations). Both obtain the identical 144 syntactic triples in one sampled semantic class. All 144 also pass the extra recovery condition. These are exact finite checks, not a universal proof or theorem discovery.

## Reproduction and freezing

Run `python3 run.py` from this directory (stdlib only). It emits deterministic `models.json`, `survivors.json` (all 144 syntactic triples), `top_candidates.json` (first 20 by total count of op nodes then lexicographic minified AST JSON), `obligations.json` (source axiom and complete universal equation templates) and `report.json` (counts and hashes). No proof is generated here. Runtime printed to stdout; deterministic report excludes variable timings. A local CPython wall-clock replay measured model generation including n2/n3 brute controls 0.974 s, shared signatures 0.092 s, class checking 0.00183 s, syntactic baseline 0.222 s. These stage timings exclude universal proof search and are machine-dependent. Including shared generation and complete syntactic-candidate reconstruction matters, not just the fast group-check phase. The term grammar is tiny and does not justify performance claims beyond the tested stage.

The frozen top cohort contains only minimum-size candidates (6 op nodes total). Multiple syntactic representatives are intentionally retained despite observational equivalence, because universal proof difficulty can differ. The solver receives these candidates as hypotheses; failure proves nothing about their universal correctness. No additional universal laws are asserted by this generator.

