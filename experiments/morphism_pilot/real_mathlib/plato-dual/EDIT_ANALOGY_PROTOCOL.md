# Cross-family graph-edit analogy retrieval (exploratory, V2)

This experiment ranks actual accepted **internal, nonterminal** Lean
before/after transition graph edits in the fixed, previously inspected V2
train-to-validation split. It does not consume proof-body expressions,
source theorem names, tactic kinds, goal IDs, or paired correspondence
labels in fixed graph embeddings. A graph edit is *observed after paid
tactic execution*, not a causal choice of the next tactic. No neural weights
are trained, no geometry fitted, no reserve or Jespers target accessed.

The candidate pool is the same for all graph, size and frequency controls:
different theorem, module and mathematical family; both transitions
nonterminal, non-identical raw before/after, not a pure goal focus reorder;
same goal-count change; before and after node count ratio between 1/2 and 2;
no exact raw endpoint overlap. Report eligible query coverage, zero and
duplicate vector counts, reuse and the distribution of candidate-pool sizes.
Require at least three candidates to compare top1 and top3. Rank by fixed
unit-normalized signed global and local edit fingerprints, signed WL delta,
and the three previously fixed frozen GNN deltas; also before-state only for
each baseline, structural size and size-delta distance, reference tactic
frequency, and uniform matched random. Tactic-frequency control explicitly
uses reference labels, never query labels. All other scores are label blind.
Tie groups contribute expected precision@k, avoiding arbitrary rank wins.

Exact parser tactic-kind match and a fixed coarse parser-kind taxonomy
are **weak syntax labels**, not independent semantic identity. Unrecognized
parser kinds have separate families rather than a single miscellaneous
class. Aggregate all queries and label-supported queries separately, as
well as macro scores across validation families. Compare with 99 label
permutations within reference module, goal delta and log2 pre-state size;
frequency control recomputed under permutations. Permutation tails are
descriptive (events within proofs correlated, multiple metrics), not formal
independent-event p-values. Do not claim semantic quality from tactic labels.

For evaluator-only source audit, return top1 candidates by distance with
one same-exact-kind and one different-exact-kind case per validation family
and per direct fingerprint, when present. These are selected after ranks
are locked, for qualitative inspection of the **pinned original Mathlib
source**; label stratum is not used to rank. Read both theorem expressions and
tactic spans and classify as shared concrete method, generic syntax/boilerplate,
different methods or unclear. Cases are not a representative sample.
A shared syntactic operation is not necessarily a mathematical bridge.
Require a verified source-to-target transformation before any semantic
transfer claim; end-to-end matched-budget trials before any search speedup
claim. No hyperparameter tuning on V2.
