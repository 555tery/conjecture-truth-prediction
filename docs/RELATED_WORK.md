# Related work

This project does not claim that assigning mathematical probabilities or binary statement judgment is new. Its proposed research focus is supervised statement-only prediction on difficult, formally grounded mathematical conjectures, with calibrated logical coherence and careful transfer tests.

- Scott Garrabrant et al., [Logical Induction](https://arxiv.org/abs/1609.03543) (2016): computational logical uncertainty and learning probabilities of logical sentences ahead of deduction. A foundational theoretical comparison, not a practical neural classifier.
- [Inductive Coherence](https://arxiv.org/abs/1604.05288) (2016): asymptotically coherent finite approximations to logical beliefs.
- Dekoninck et al., [Creating Post-Training Datasets for Research-Level Mathematics](https://matharena.ai/training/) (June 2026): BrokenArXiv-Training original/false pairs and research-level true-or-false evaluation; authors report Qwen3.6-35B near 60% and improved distilled Qwen3.5-2B performance. Their system trains on reasoning traces, while our initial hypothesis is a direct classifier with no generated proof/reasoning objective.
- [BrokenMath](https://arxiv.org/abs/2510.04721): evaluation of false mathematical statements and theorem-proving sycophancy.
- [Formal Conjectures](https://arxiv.org/abs/2605.13171): research-level Lean formalizations, including open and resolved problems.
- [Faults in Our Formal Benchmarking](https://arxiv.org/abs/2606.29493): benchmark statement fidelity and evaluation defects; motivates verification of the exact claim and data.
- [METR independent assessment of Anthropic models](https://evals.alignment.org/blog/2026-12-22-anthropic-alignment-assessment/), Dec22 2026: illustrates Model 7's concise disproof of a recently resolved volume conjecture for all knots with explicit CoT disabled. The report is motivation for studying direct judgment, not evidence that a classifier alone can solve open conjectures, nor that hidden computation is absent.


## Detailed prior-art review

See [the 25 December research audit](PRIOR_ART_REVIEW.md) for the closest trained classifiers, runnable weights, ETP/Topaz results, mathematical truth data, logical coherence literature, and the proposed grouped out-of-distribution experiment.

Important split detail: [Topaz's released dataset](https://huggingface.co/datasets/adamtopaz/equational_dataset) assigns half of the equations to train and the other half to validation/test, with validation and test randomly divided from the latter pair pool. Thus validation and test may share equation endpoints. The earlier October 2024 experiment used the distinct 75%-equation training split. Our proposed split holds out semantic families separately for training, calibration and final test. Also see [Estimating the Probability of a Conjecture to be a Theorem with PLN for Inference Control](https://aitp-conference.org/2025/abstract/AITP_2025_paper_2.pdf) (AITP 2025), a related evidence/inference approach rather than a statement-only neural classifier.
