# Research contribution guidance

- The primary research question is probability-guided discovery of nontrivial theory morphisms for automated theorem proving in Lean (see docs/MORPHISM_RESEARCH_PLAN.md). General conjecture truth prediction is a longer-term motivation.
- The neural model returns a scalar existence estimate or ordering score; it does not produce a map or proof. Symbolic search may propose mappings and obligations, and only kernel-checked certificates can establish valid transport. Do not discard branches solely on learned scores.
- Distinguish structural correspondence, axiom-preserving interpretations, equivalence, faithful embedding, and actual proof-goal closure. Count only nontrivial certified transfers and record direction and assumptions. A typechecked theorem without the intended meaning or relying on hidden target proofs is insufficient.
- Measure end-to-end Lean goal closure and cost under equal budgets, together with certified bridge yield, against strong symbolic baselines; report negative results and unknowns honestly. Keep entire morphism families separate across data splits, not just individual examples.
- Do not use proof-search failure, absence of literature, or an unfinished Lean proof as a false or independent label.
- Preserve exact claim semantics, assumptions, source, license and verification provenance.
- Group original and transformed statements across splits to prevent leakage. Strip identifying metadata and answers from model input. Keep test sets frozen.
- Respect logical complementarity under negation; measure equivalence and implication consistency separately.
- Separate model outputs and experimental evidence from established mathematics. Never describe a probability as a proof or a scientific record.
- Use small reproducible experiments first; report actual executions, exact versions, resources and limitations. Do not silently invent measurements.
- Keep documentation and commit messages clear; consolidate related changes into atomic commits. Avoid unsolicited outreach or submissions.

- **Held-out Burnside/YBE isolation:** no rack, quandle, skew-brace, YBE, Burnside, faithful group action/marker or derived benchmark examples in training. Exclude `heldout_burnside/`, `docs/BRACE_BURNSIDE_BENCHMARK.md`, related experiment results and all gold/target proof or aliases from any model-visible retrieval or features. This applies to both neural scoring and answer-specific symbolic heuristics. Generic grammar and target obligations are allowed; evaluate on exact proof checks. Do not change the test split based on observed results.
