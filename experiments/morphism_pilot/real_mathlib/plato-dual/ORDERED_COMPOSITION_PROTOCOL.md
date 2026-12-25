# Ordered proof-fragment composition

Fixed, preregistered length-2/3/4 windows from observed provenance-contiguous focused Lean paths only. A window is eligible only when every step retains an open goal and none is a pure focus reorder. No terminal closure or stitching across rejected events. V2 push run is an engineering pilot, not confirmatory; use dispatch inputs to run independent V3.

The evaluator compares position-sensitive concatenations of unit edit vectors with unit pooled bags, reverse-order controls, initial states, size paths and uniformly matched references. WL and three seeded frozen GNNs are untrained. All methods see identical candidate pools restricted by distinct theory/proof, identical ordered goal-count differences, node-count ratio at every position in [1/2,2], and no common raw state hash. Three metrics per parser label: entire ordered sequence exact, fraction of matching positions, and multiset overlap irrespective of order. No semantic or search-speed claim follows from these proxy metrics. For uncertainty, aggregate overlapping windows within theorem and paired cluster-bootstrap the theorem-macro difference from matched random (not reported for <5 theorem clusters); this is descriptive and not adjusted for multiple comparisons. Record all candidate matches, exact-support counts, and source spans. The after-state is retrospective information; in prospective search it is available only through a charged preview.

Run from experiments/morphism_pilot:
```
node real_mathlib/plato-dual/encode-shape-traces.mjs RAW ENCODED
node real_mathlib/graph-edit/encode-edits.mjs RAW EDITS 256
python real_mathlib/plato-dual/test_ordered_composition.py
python real_mathlib/plato-dual/ordered_composition.py RAW ENCODED EDITS real_mathlib/trace-corpus-v3/cohort.json
```
Workflow requires exact source artifact id, zip hash and versioned cohort; reserve files never extracted. Default artifact is V2. 
