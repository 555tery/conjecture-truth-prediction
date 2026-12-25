# Set-family Hall theorem → bitmask scheduling

The visible source context is a family of finite subsets, via an existing Mathlib theorem:
`Finset.all_card_le_biUnion_card_iff_exists_injective` at revision
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
The target context independently defines eligibility by bit positions of six literal masks and
availability by an arbitrary set of slots. Target feasibility is injective assignment; its
capacity condition uses filtering, not source-family unions. The input files do not provide
the hidden row and column correspondence.

Run from any directory:

```sh
node /path/to/hall-mask-port/solve.mjs /tmp/hall-mask
lake env lean /tmp/hall-mask/GeneratedTransport.lean
```

The solver exhausts all 6!×8! row/column permutations and also factors the constrained
column search for each row permutation. The two exact methods identify a unique
correspondence. Generated Lean checks all 48 bit-to-membership equivalences, transports
the cardinality of every neighbor set under equivalences, and uses the named existing
Mathlib Hall theorem explicitly in both directions. The target theorem is universal over
all possible sets of operational slots. The independent JS audit additionally checks every
one of the 256 availability masks by both Hall inequalities and direct injective assignment
search, without feeding any schedule or Hall decision into correspondence search.

This is a fixed planted correspondence benchmark, not an organic research discovery. The
target statement can in principle also be translated directly to generic Hall on the target
relation; it is not alleged that our map grammar is the only mathematical proof. This fixture
tests automatic explicit cross-representation theorem transport, not theorem novelty. Lean
compilation is pending.

Keep `GeneratedTransport.lean` and `report.json` out of model inputs: they contain
the evaluator-only discovered maps, target proof, and exact target audit answers. Only
`Source.lean`, `Target.lean`, source and target JSON definitions, and the declared search
grammar may be used for blind search.
