# Fixed proof-term geometry

This is a descriptive, no-neural-training experiment. It reads **only the
pinned Mathlib** trusted library declarations and exports the elaborated
kernel proof value of each selected root theorem, its statement, and the
types of direct referenced symbols. Dependency proof bodies are never
expanded or exported. This is evaluator-only data and must not be supplied
to the strict proof-search or morphism-predictor features.

Two separate cohorts:

- **registry:** the same 386 (expected) known reciprocal OrderDual theorem
  pairs as the previous type-only run. This is a nonblind exploratory
  extension, and generated dual proofs are not independent discoveries.
- **same_type:** exact structurally matched statement pairs from the same
  module, after erasing binder names and metadata. Neither theorem may
  have a registry translation; both must have distinct proof expressions
  after binder anonymization; neither proof may directly mention the
  paired theorem. This is an opportunistic sample from fixed module/family
  splits. It is **not** a verified independent-authorship cohort:
  both terms may invoke a shared lemma or differ through a wrapper.
  Constant-headed proofs and direct-reference counts are reported rather
  than used to infer author independence. Sparse splits are reported
  as insufficient, never filled by selecting on validation outcomes.

Proof graph features preserve de Bruijn indices and typed ordered syntax
roles with anonymous local symbol sharing. DAG sharing represents syntax,
not explicit occurrence-level binding edges. Symbol and theorem names,
module names and pair IDs never reach encoder inputs. Module/family
metadata is used solely for cohort definition and evaluation grouping.

Each graph is independently encoded with the same fixed WL histogram
and optional seed-frozen two-layer relational message passer (random
weights; no training). Compare root proof-reachable graph, statement-only
and combined graph. Reachability discards root statement-only nodes in
proof-only mode. Statement-only is a confound/control, especially for
same-type pairs. Evaluate raw identity, train-only PCA projection with
identity, translation, orthogonal map and global scalar. Anchor shuffles
provide a negative reference; raw duplicate embeddings, exact anonymous
combined graphs, and cross-split equal vectors are reported. There is
only one map per cohort/mode, not per pair. Validation is exploratory;
the workflow does not auto-evaluate test. Disjoint theorem families do not
guarantee disjoint structural fingerprints.

The root graph describes final proof syntax, not tactic chronology.
A positive result can support a representation hypothesis; it neither
verifies proof-search speedup nor proves that alternative proofs follow
similar time-ordered paths. A lexical source/target orientation in the
same-type cohort has no mathematical direction: interpret any fit
accordingly. The temporal trajectory experiment remains separate.

## Predeclared distinct-proof test

The green extraction run 51789931988 produced 36 same-type pairs with
17 train, 0 validation, and 19 test. Since validation contained no cases,
there is no metric-dependent selection or model tuning for this cohort.
The separate `plato-same-type-proof-test.yml` workflow verifies the exact
artifact ZIP digest, extracts only its `same_type` files, and runs the
unchanged fixed encoders, dimensions, seed, geometry and shuffled controls
on the 19 predeclared test pairs. It never extracts or evaluates the
registry test corpus. Treat the result as a small exploratory descriptive
measurement, not a definitive independent-author generalization test.
