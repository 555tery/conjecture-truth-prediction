# ETP term-interpretation smoke tests

This is a minimal, reproducible pilot for discovering a single term (t(x,y)) such that, in every magma satisfying a source equation, the derived operation is commutative. These are one-way term interpretations, not recoverable theory equivalences.

## Source and attribution

The only external inputs are equation IDs 4293, 4321, 4343 and 43, taken from the [Equational Theories Project, pinned equations.txt](https://github.com/teorth/equational_theories/blob/e63be5c60c9150753d843d4ca6cfeda494f7f90f/data/equations.txt), one-indexed lines. The upstream project and its data use [Apache-2.0](https://github.com/teorth/equational_theories/blob/e63be5c60c9150753d843d4ca6cfeda494f7f90f/LICENSE) (license reproduced here). No upstream solver or proof source is imported. The cases were reported previously in [ETP PR #761](https://github.com/teorth/equational_theories/pull/761); the construction is not novel. They were selected after literature review, so this is not a blind test of human case selection. The generated candidate is not supplied to the executable.

## Run

```sh
python3 run.py --lean lean --out /tmp/etp-results
```

Defaults: at most four binary operation nodes per synthesized term; proof BFS permits at most five operation nodes per state and 20,000 visited states per candidate. Python standard library only; tested with Lean 4.37.0. The output files are positive.lean, corrupt.lean, and report.json. The reference run under out/ is retained for comparison. The positive file contains universe-polymorphic definitions of candidate terms, proof traces, and #print axioms. The corrupt file has a verified Fin 2 source-model certificate and a false equation asserting that the unchanged operation commutes. Lean must reject the false claim specifically.

## Comparison

The common grammar has 550 terms, of which 504 contain both variables. All methods exclude projections and require both arguments to be semantically essential on at least one noncommutative source model among all labeled magmas of order 2 or 3. The baseline tries each eligible term in size order. The filter rejects candidates failing commutativity on any such finite model, and the dedup variant retains the first representative of each finite operation-table signature. Finite signature equality is only a heuristic, not universal equality. The proof search uses bidirectional matching of the source equation at every subterm, records predecessor paths, then emits explicit Lean calc/congrArg proof terms. The report counts rewrite trace successes separately from the three emitted and kernel-checked candidate certificates.

**Important stronger control:** the three source equations are already of the syntactic form (t(x,y)=t(y,x)). A direct extractor checks this pattern and tests the source left-hand side as a candidate. It solves every case in one try, without term enumeration. These are therefore smoke tests, not evidence that synthesis outperforms a strong symbolic approach. All three kernel certificates require just a single source-axiom application. Their proofs import no ETP declaration and depend on no axioms. The source-model and corrupt-control validation use the Lean core finite decision procedure.

The generic enumerator attempts 504 candidates per case; finite filtering leaves two candidates per case, and finite semantic dedup leaves one. All methods find a single-step proof. The first-success attempt count is 3, 4 and 5 for enumeration; all other methods use one proof attempt. Finite filtering has more total CPU time than enumeration on this example, after counting preprocessing. The direct pattern control is the appropriate strongest baseline for these three cases.

Future work requires equations or multiple-axiom systems for which the target interpretation needs nontrivial derivations, ideally also reverse recoverability. The Tarski 543 case is deliberately not included in this minimal smoke test: its source has three variables, non-size-preserving rewrite steps and FO recoverability, unlike the current binary-law fragment.
