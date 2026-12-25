# Dataset and labeling protocol

## Candidate sources

- [Mathlib](https://github.com/leanprover-community/mathlib4): machine-checked true propositions. A negation of a proven proposition is a mathematically false label in the same context; this alone is too easy as a training distribution. Add certified minimally different positive and negative variants to mitigate syntax shortcuts.
- [BrokenArXiv-Training](https://matharena.ai/training/): 3,226 original/perturbed pairs (6,452 individual claims), with AI verification and source metadata. Its authors estimate 10–15% noise; do not treat every pair as kernel-verified, and honor each source license. Use as a weakly labeled or audited secondary dataset, not gold ground truth.
- [Lean proof or refute 300](https://huggingface.co/datasets/xlr8harder/lean-proof-or-refute-300): evaluation candidates with proof/refutation certificates and correlated theorem families. Respect intended evaluation use.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures): Lean research problem statements, both open and solved. Inspect exact formal target and original resolution; do not label a statement true simply because its associated theorem is written with `sorry`, or false because it is unsolved.
- [OpenConjecture](https://github.com/davisrbr/conjectures-arxiv): source for real-world conjectures and future blind evaluation; model-reported attempted resolutions are not ground-truth labels.

Prefer individually verified counterexamples and exact Lean proposition proofs. For real resolved conjectures, confirm the original proposition, resolution date, exact proof/reference, and assumptions. For independence, retain the separate axiom-relative label and proof of independence.

- [Equational Theories Project dashboard](https://teorth.github.io/equational_theories/dashboard/): 22,028,942 nonreflexive implications of 4,694 laws; Apache2. Strongest first pilot corpus. Split entire equivalent/dual/template families and both endpoints, not random edges; hide equation IDs. Distinguish finite and arbitrary magma graphs.
- [Lean Workbook](https://huggingface.co/datasets/internlm/Lean-Workbook): released proved/disproved trace subset; reconstruct and replay full statement or negation, extract only verified labels. See the [detailed source audit](PRIOR_ART_REVIEW.md#4-data-acquisition-and-leakage) for further sources and caveats.

## Proposed record (internal data metadata, not model input)

- stable id, statement_family_id, source_document_id, domain;
- Lean version/imports, proposition, necessary definitions, assumptions, interpretation/axiomatic context;
- optional faithful LaTeX text;
- truth_label: true | false | null;
- theory_status: provable | refutable | independent | unknown;
- evidence_type, proof or counterexample locator, verification method, verified commit/hash;
- original statement date, resolution date if known, source URL, license, split, review status;
- certified negation/equivalence/implication edges.

Null means no established label. Never coerce null to false. Inference sees only mathematical content and necessary context.

No raw third-party data or model weights are vendored at this stage. Download only appropriately licensed data and retain licensing and provenance; do not expose credentials or irrelevant private information.

## Splits

Group by theorem family, source paper, derived transformation and proof dependency. Keep related originals, negations, perturbations and paraphrases in the same split. Deduplicate canonical propositions and near duplicates. For historical forecasts, train only on information available before chosen cutoff, run prospective blind tests where possible, and distinguish possible pretrained-model memorization from demonstrably new data. Hold out entire mathematical domains/families and report temporal performance separately.

Audit data by independent verification, including both truth polarities and intentionally difficult controls. Do not silently drop failures or use the test set for model selection.
