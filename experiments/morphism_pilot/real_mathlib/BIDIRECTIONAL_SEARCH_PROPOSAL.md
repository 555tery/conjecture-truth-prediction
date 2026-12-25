# Prospective experiment: bidirectional typed proof search

Status: design only. No new theorem or performance result is claimed. The strict Jespers/Burnside endpoint benchmark remains UNKNOWN.

For a judgment `Γ ⊢ G`, maintain two separate bounded frontiers:

- Forward facts and typed terms derivable from source assumptions using approved declarations and generic inference; every accepted fact carries its Lean proof term or checked construction.
- Backward obligations sufficient for the original goal under explicit substitutions and local contexts; applying a theorem backward introduces its premises, never asserts the converse of an implication.

A join occurs only when Lean checks type compatibility, dependent substitution, scoping, and all residual obligations. The final exported proof must close the exact original goal with the allowed transitive axioms and audited dependencies. Track whether the source is genuinely used; a direct independent proof is a different success.

Use a structural index over elaborated proposition/term types to retrieve potential frontier joins; definitional equality/unification and kernel certification remain symbolic. An optional learned score ranks eligible frontier pairs, not theorem truth or an unchecked proof. Candidate graph features must include both proof contexts, distinct binders/universes, shared constant references, and unresolved metavariable constraints. No learned pruning; a fair scheduler retains a symbolic fallback.

Evaluate on source-independent historical Mathlib controls first, then on the fixed conditional Jespers/Burnside endpoint without any known bridge, intermediate formula or proof labels in training. Matched controls: forward-only, backward-only, bidirectional symbolic, bidirectional with learned priority. Match the action grammar, allowed library and total resource budget; charge expansion, indexing, join checks, graph construction and inference. Compare time and number of kernel-validated attempts to the first complete proof, or report UNKNOWN at budget exhaustion. A successful join or increased depth alone is not a complete proof. No assumed exponential speedup: branching and search-space asymmetry may remove the advantage.
