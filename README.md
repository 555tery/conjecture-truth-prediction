# Probability-guided theory morphism discovery for Lean

A research project on learned mathematical bridge discovery, deterministic symbolic search, and formally verified theorem transfer in Lean 4.

## Central research question

**Can a model trained on formal graphs of mathematical theories measurably accelerate the discovery of previously unseen, nontrivial theory morphisms by scoring candidate pairs of theories, local subtheories, and partial mapping states, while an independent symbolic solver and the Lean kernel retain mathematical soundness and completeness within an explicitly bounded search class?**

The practical objective is to help Lean automated theorem provers close goals by reusing results across mathematical theories, rather than proving analogous facts repeatedly. A probability is only a search priority. The neural model does not generate proofs or construct morphisms; the symbolic solver proposes candidate states, constructs and verifies the mappings, and transports source theorems into an actual target goal. We keep unproved obligations explicit.

- **Input:** typed formal graphs of source and target theories, optional partial correspondence, and a specified class of admissible transformations.
- **Model output:** scalar probability estimate or ranking score of existence of a suitable bridge/continuation. An optional separate budget-success or cost score is not mathematical truth.
- **Search:** deterministic constraints, term enumeration, and fair probability-guided prioritization. No branch excluded solely because of a learned score.
- **Verification:** Lean kernel checks typed interpretation, preservation of required axioms, and the actual target theorem. Negative results are scoped to the explicitly searched class and fully decidable verified obligations.

Success requires reproducible gains in the number of distinct certified bridges and actual held-out Lean goals closed, over strong symbolic baselines under matched computational budgets. Merely finding similar statements, or more bridges without helping proofs, is not sufficient.

## Plans and evidence

- [Plato-transfer: exact certificate geometry, results and prior-art audit](experiments/morphism_pilot/real_mathlib/plato-dual/PLATO_TRANSFER_AUDIT_2026-12-27.md) — a restricted submodule certificate theorem, negative learned-transfer benchmarks, prior mathematical duality, and the next exact solver experiment.
- [Flagship Burnside–brace–YBE benchmark](docs/BRACE_BURNSIDE_BENCHMARK.md) — blind reconstruction of our existing multi-theory transfer, with progressively harder obligations.
- [Central research plan](docs/MORPHISM_RESEARCH_PLAN.md) — task definition, architecture, training data, bounded guarantees, and Lean proof-utility benchmark.
- [Focused novelty audit](docs/MORPHISM_NOVELTY_AUDIT.md) — strong precedents that narrow the claim.
- [Symbolic and learned morphism review](docs/SYMBOLIC_MORPHISMS.md) — prior art, Left to Solve integration, deterministic search and learned ordering.
- [Real Mathlib pilot](experiments/morphism_pilot/real_mathlib/README.md) — actual structure instances and source theorem calls, anonymized Lean type graphs, compiler-checked candidates and held-out Schreier gold proof (CI pending).
- [First neural A/B results](experiments/morphism_pilot/NEURAL_AB_2026-12-25.md) — negative elapsed-time result on simple group-word search; complete search coverage preserved.
- [Exact bounded interpretation pilot](experiments/morphism_pilot/README.md) — generic equational input, exact group and abelian group normal forms, partial mapping search, scalar ordering interface and generated Lean transport.
- [Experiment log](experiments/README.md) and [bounded rack enumeration](experiments/rack_bridge_enumeration.mjs) — the latter is a reproducible toy operation-recovery experiment, not a general theory-morphism solver.

## Longer-term motivation: general conjecture truth prediction

The original question remains active as a longer-term motivation: can a model estimate calibrated, logically consistent probabilities for arbitrary precise mathematical conjectures without generating proofs? The present morphism problem is a more concrete instance with independently verifiable positive labels and a direct downstream use for automated proof search. The broader objective is documented in [conjecture truth research plan](docs/RESEARCH_PLAN.md), [dataset protocol](docs/DATASET.md), [related work](docs/RELATED_WORK.md), and [initial prior-art audit](docs/PRIOR_ART_REVIEW.md). Logical independence is not the same as failure to find a proof.

## Status

The [exact bounded interpretation pilot](experiments/morphism_pilot/README.md) now performs complete search over a small group-word grammar, produces exact partial-state labels, and generates Lean proof-transport examples. Node tests and all three generated Lean rack transports passed. The first small neural MLP was trained and compared with symbolic ordering; it reduced node counts against MRV but did not improve wall time. Broader Lean goal-closing gains have not been measured, and no open conjecture has been resolved by the proposed system. The evidence for relevance to Lean motivates the experiment; it does not establish that the new architecture works.

## License and citation

Software and Lean formalizations are licensed under [Apache-2.0](LICENSE); original author-owned research prose, documentation and illustrations under [CC BY 4.0](LICENSES/CC-BY-4.0.txt), subject to existing file-specific terms and third-party/coauthor rights. See [LICENSING.md](LICENSING.md) and [CITATION.cff](CITATION.cff). Please cite the specific result and its authors when using mathematical results.
