# Conjecture Truth Prediction

An experimental research project on learning calibrated probabilities for mathematical conjectures, without generating proofs at inference time.

## Research question

Can a model learn a useful, logically consistent estimate of whether a precisely stated mathematical conjecture is true or false, including when it encounters a previously unseen family of statements?

The intended input is a Lean proposition with enough definitions and context to determine its meaning. LaTeX is a possible interface, with formalization checked separately. The output is a pair of probabilities, not a proof:

```json
{"true": 0.83, "false": 0.17}
```

The numbers above are an illustrative output, not a result of a trained model.

The model should obey complementarity under negation: p(¬H) = 1 − p(H). We also investigate agreement under equivalence, inequality under implication, and the distinction between empirical uncertainty and independence from an axiomatic theory.

## Project structure

- [Research plan](docs/RESEARCH_PLAN.md): task definition, architecture, coherence constraints, experimental design and limitations.
- [Dataset protocol](docs/DATASET.md): labels, sources, provenance and leakage controls.
- [Related work](docs/RELATED_WORK.md): logical uncertainty, mathematical judgment benchmarks and existing datasets.
- [Prior-art and implementation review](docs/PRIOR_ART_REVIEW.md): direct existing ETP classifiers, available weights, data audit and concrete first experiments.
- [Theory-morphism research plan](docs/MORPHISM_RESEARCH_PLAN.md): specialized probability-guided search, bounded guarantees, training data and held-out evaluations.
- [Symbolic morphism review](docs/SYMBOLIC_MORPHISMS.md): deterministic and learned precedents, LTS Wiki and reproducible bounded pilot.
- [Experiment log](experiments/README.md): reproducibility protocol and planned baseline comparisons.

## Status

Research design and a small symbolic pilot only. The immediate focus is the specialized theory-morphism predictor and verified search. No model has been trained, no model accuracy has been measured, and no open conjecture has been resolved. Future predictions can guide the allocation of proof-search and counterexample-search resources; they are not mathematical evidence of truth or falsehood.

A separate research direction is predicting whether a statement is provable, refutable or independent relative to specified axioms. Independence and unproved status must never be treated as the same label.
