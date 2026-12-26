# Exact pointed-core and certificate transfer pilot

2026-12-27. Isolated development experiment following the [Plato-transfer audit](../plato-dual/PLATO_TRANSFER_AUDIT_2026-12-27.md). Six independent implementation/checking lanes. No learned policy, protected Burnside target, or Mathlib theorem answer is used. This is a finite-field, synthetic/known-law pilot, not a discovery of unknown inter-theory morphisms.

## What runs

- `certificate.py`: compact route basis and full-route reference, exact linear elimination over Q or prime F_p, checked positive coefficient matrix or independently checkable inconsistent-row witness, optional variable-order premises.
- `core.py`: universal finite pointed labeled module from a term, exact affine space of label/mark-preserving homomorphisms; Fitting reduction using a singular admissible endomorphism. The map searches enumerate either affine coefficient assignments or projective kernel vectors, whichever is smaller, and report a cap as uncertified. Every intermediate retract is checked even when minimality is uncertified. `solve_via_core` lifts a homomorphism back to an original occurrence matrix, checking compact and optionally full equations. Exact finite field only for this core implementation.
- `invariant.py`: slow bounded canonical coordinate form of a span-reduced pointed labeled object by full GL enumeration; apply after certified minimal core reduction for invariant comparison. A key miss caused by the dimension/order bound is unknown, not a mathematical counterexample. Fixed prime fields {2,3,5,7}, rank <=3, <=20,000 GL elements. Label order is part of the key.
- `hypotheses.py` and [proof and scope](HYPOTHESES.md): independently evaluate subspace semantics and construct a canonical finite countervaluation for failed coefficient system, including atomic ordering premises. The premises extension is an elementary written proof, not a Lean theorem in this pilot.
- `benchmark.py`: direct full vs compact matrices, hom space vs reduced-and-lifted core; transform a known source inequality by duality, redundant absorption, or a modular context and obtain the target certificate by composing explicit bridges or using a common bounded canonical key. Source proof preparation time is separated. All positive transferred matrices checked using full rectangle conditions. These are deliberately related equivalent presentations inside submodule lattices, not held-out unrelated mathematical theories.

Run from this directory (Python 3.12 used, standard library only):

```sh
python3 -B certificate.py
python3 -B core.py
python3 -B core_integration_test.py
python3 -B invariant.py
python3 -B test_hypotheses.py
python3 -B benchmark.py --out /tmp/benchmark.json
```

## Executed on cloud CPU

- 1,200 deterministic full/compact/dual field-pair tests passed, including modular examples and Fano characteristic controls.
- 100 complete tiny endomorphism/idempotent enumerations independently match core ranks and exact affine map sets. 168 compared term pairs: all decisions match, 74 positive matrices lifted through the core and checked by both banks, 30 duplicate-syntax equivalence pairs obtain equal canonical keys. Cap zero left 126 pairs with uncertified minimality but still exact homomorphism decisions because the partial retractions preserve equivalence.
- 168 GL(3,2) basis changes and redundant generator presentations preserve invariant; 129 terms, 21,672 successful direct geometric transports and 2,795,688 inclusion comparisons. 360 ordered four-line configurations over F5 have identical subset rank profiles but three canonical isomorphism classes (120 each), a useful discriminating control equivalent to projective cross-ratio. Not all these configurations arise from lattice terms or constitute independent theorem proofs.
- 385 exhaustive subspace-pair operation checks, 800 exhaustive conditional formula/field combinations (608 true, 192 explicit countermodels), 1,200 random conditional combinations incl. hidden premise labels (672 true, 528 explicit countermodels). Independent dimension-2 explicit-vector valuation enumeration agrees on the bounded exhaustive cases. Reversed-premise duality checked.
- Fano identity positive over F2 and negative over F3, F5, F7; matrix from F2 does not transfer across these characteristics.

[Raw benchmark](benchmark_results.json), [summary](benchmark_summary.json) (one paired pass on local cloud CPU; small timings, no kernel costs): all 47 decisions agree (24 positive/23 negative, 19 independently known labels), both sides certified for all; at least one core dimension decreased in 30/47 pairs. Total full→compact rectangle equations 1092→385. Median full .116 ms, compact .092 ms, direct hom .217 ms, reduced hom with coefficient lift .812 ms.

48 transformed targets: 16/16 dual replays, 32/32 with independent-symbolic bridges (16 modular, 16 absorption) and 19/32 with limited canonical key (8 modular, 11 absorption). Every resulting 67 positive replay matrix passes full checks. Median target direct solve vs replay: dual .099/.022 ms (source preparation .075 ms); modular .237/.652 ms bridge and 2.50 ms key; absorption .508/.862 ms bridge and 4.11 ms key. Canonicalization and fresh bridge search do **not** show general speedup; dual replay is a cheap useful narrow control. These are synthetic related presentations. Metrics are Python, not Lean heartbeat/elapsed timings, and no new open theorem has been established.

## Lean verification and provenance

`lean/` includes the seven minimal unchanged original files from the user-supplied bundle `0f40482053f79bcf03c55dda038782ba5b4e2ca5`, branch `research/plato-transfer`, checked byte-for-byte: LatticeCalculus, LatticeMachine, DualKey, Routes, MatrixKey, RouteBasis, Universal. They are original repository Apache-2.0 code; see the root NOTICE, LICENSE, LICENSING.md and CITATION.cff. The other archive files, original evaluation data and protected targets are not imported. Mathlib dependency retains its license. Parent Lake pins Lean 4.37.0 / Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a.

`lean/generate.py` converts 7 direct fixtures (5 integral, 2 F2-specific), 8 exact core-lifted fixtures and 6 composed bridge/key replay fixtures into 21 concrete `from_basis` certificates and semantic law theorems; integral certificates use `Int.castRingHom` and can prove the law over any ring. Separate positive and deliberately corrupted negative certificate tests are specified in GitHub CI; `lean/audit.py` verifies all declared axiom records and allowlists only propext, Classical.choice, Quot.sound. Python generation and arithmetic validated; the fresh independent Lean kernel result is pending CI, not claimed locally. Core minimality and search algorithm themselves are not yet formalized. This approach checks actual produced matrices, rather than accepting a theorem merely because another tactic knows it.

## Interpretation and next gate

A minimal marked representation removes redundancy up to labeled isomorphism, a special case of classical minimal free realizations of positive primitive formulas ([Gregory, Lemma 1.8](https://lorna-gregory.netlify.app/GregoryEricepreprintversion.pdf), Prest), not a newly invented theorem. The exact matrix criterion and same-solution duality have the Hutchinson–Czédli / Czédli antecedents in the audit. Our implementation provides a reproducible sandbox to determine *when* canonicalization and reuse actually pay off. Next: independent kernel CI, real pre-theorem `Submodule` clauses with disjoint families, standard `order` / `aesop` / `grind` and direct elimination baseline, amortized repeated-use experiments, then genuine interpretation between different structures (e.g. known Z-module/abelian-group or vector-space relation). No extrapolation to a universal geometry of all proofs.
