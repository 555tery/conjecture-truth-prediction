# Research contribution guidance

- The primary target is calibrated true/false prediction from a precise conjecture, not proof generation.
- Do not use proof-search failure, absence of literature, or an unfinished Lean proof as a false or independent label.
- Preserve exact claim semantics, assumptions, source, license and verification provenance.
- Group original and transformed statements across splits to prevent leakage. Strip identifying metadata and answers from model input. Keep test sets frozen.
- Respect logical complementarity under negation; measure equivalence and implication consistency separately.
- Separate model outputs and experimental evidence from established mathematics. Never describe a probability as a proof or a scientific record.
- Use small reproducible experiments first; report actual executions, exact versions, resources and limitations. Do not silently invent measurements.
- Keep documentation and commit messages clear; consolidate related changes into atomic commits. Avoid unsolicited outreach or submissions.
