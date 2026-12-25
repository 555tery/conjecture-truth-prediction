# Exact equational graph TRAIN corpus

No group-to-action, torsor, rack, quandle, brace, YBE, Burnside, or faithful-action examples or derivatives are included. 240 unique generated source axiom sets modulo all six permutations of its three binary operations, across 12 target signatures. This is a finite bounded-grammar experiment, not a proof of semantic inequivalence of all source presentations.

## Reproduction
`node equational-graphs.mjs OUTDIR full` generates `equational-graphs.jsonl.gz` and separate `equational-graphs-metadata.json`. Use `family` or `monoids` instead of `full` for alternative disjoint family splits. The deterministic seed is recorded in metadata. To avoid recomputing normal forms, `node equational-resplit.mjs FULL_DIR OUTDIR family` is exactly equivalent to regenerating with family mode, while retaining labels and graphs.

- full: every case train; never use this variant for held-out-family metrics. Reserve external unrelated families for downstream test.
- family: all lattice/Boolean/semilattice targets train; all free-word monoid targets validation; all commutative monoid/semiring targets test. This groups commutative monoid with semiring because of the additive subtheory. It still shares generic associative laws across the word/commutative families.
- rotate1 and rotate2: predeclared cyclic rotations of the family assignments. Do not select based on held-out results.
- monoids: free and commutative monoid targets train, order/Boolean validation, both semirings test. This groups all monoids but semiring contains additive monoid structure. Do not treat either split as complete mathematical independence.

## Exact labels
Candidates are target terms in two ordered arguments with <=3 target operation occurrences (constants count). Terms are sorted by occurrence count then syntax, deduplicated by exact target normal forms, first 16 retained. A complete map assigns one candidate to each source operation; at least one operation must semantically depend on both inputs. Every possible admissible map is enumerated. A partial mapping (1 or 2 assigned symbols) is positive iff at least one admissible full mapping satisfies every source equation under target axioms. Negative = no completion within the declared finite candidate list. No out-of-budget or unknown gets label 0.

Decision procedures:
- semilattice: joins of free variables correspond to bitsets; bottom is the empty set where included;
- distributive lattice and Boolean algebra/ring: two-element algebra generates the relevant varieties, hence four-variable truth tables decide equations (not finite random testing);
- semigroup/monoid: free words, with empty unit for monoid; free monoid involution uses signed letters and reversed order, with no cancelling inverse operation;
- commutative monoid: multiplicity of each free letter;
- commutative semiring: canonical finite N-polynomials (sparse monomial map with exact integer coefficients); no unit in the non-unital version.
All written target axioms are independently checked in these normal forms. Source constraints use 4–9 laws drawn reproducibly from an operator-parametrized pool; positive presentations are built by sampling laws satisfied by an admissible map, negative presentations sampled and exactly checked. Graph states sampled up to 125 positive and 125 negative per presentation; this intentionally changes class prior. Calibration against unsampled state distributions requires adjustment or exhaustive evaluation.

## Common graph encoding
One record: {id,family,split,nodes,edges,label}; features each length 32 binary floats. Tags onehot indices 0 theory,1 sort,2 symbol,3 axiom,4 apply,5 variable,6 partial assignment,7 candidate term; roles onehot 16 source,17 target,18 mapping; arity onehot 20..24 (0..4, clamp 4); anonymous variable slot 25..28 (0..3, clamp). Unused positions zero. Edges triples [src,dst,type]: 0 theory→sort;1 theory→symbol;2 theory→axiom;3 axiom→lhs;4 axiom→rhs;5 apply→symbol;6..9 ordered children;10 variable→binder;11 partial→source symbol;12 partial→candidate term;13 symbol→sort;15 candidate term root→variable. Relation14 reserved. Co-reference is by shared variable node within an equation, argument position explicit. All graph source and target axiom identities represented, no declarations' names or proof result in feature channels. `id`, `family`, and `split` are metadata only, not model input. The metadata file contains actual assignments, labels, axioms, candidate lists; never expose it as input features or use across train/test without filtering. 
No source proof bodies, gold bridge, or target solution included. These are synthetic equational presentations with exact mathematical decision procedures; there is no separate Lean kernel certificate for every training label. Metrics must aggregate by presentation/family, not regard 39k correlated graph states as independent trials.
