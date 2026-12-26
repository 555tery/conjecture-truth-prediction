# Formal proof geometry: six-agent council, 2026-12-27

Status: research question and proposed protocol, not a new experimental result or theorem about all proofs.

## Scope correction

The original hypothesis concerns shared latent geometry across mathematical theories, including alignment of reasoning operations and optimization directions by simple geometric transformations. The exact lattice/route-matrix experiments establish a restricted, known algebraic symmetry; they do not establish this hypothesis. Distinguish:
1. structural invariance of formal derivations;
2. empirical functional transfer across representations of previously unseen derivations;
3. a continuous optimization mechanism for discovery of proofs.

The third is a potential application, not evidence for the first two.

## Why formal proof does not require an LLM

A fixed Lean proof term has a definite type-checking outcome in its fixed environment. Search for a proof is a different question. Let a state include the environment, dependent local telescopes, open goals and shared metavariable/universe assignments. A fully specified action in a fixed execution context induces a partial transition T_a. This is a typed directed graph (or hypergraph when a rule produces multiple obligations). Its proof-producing edges can be checked; computational failure/timeout is not refutation.

Any finite state graph admits a trivial exact one-hot representation e_s, with linear maps M_a e_s = e_{T_a(s)} for defined transitions. Thus mere embeddability in a real vector space is not interesting. In a one-hot encoding, any permutation of states is orthogonal and all distinct points have equal Euclidean distance. General invertible coordinate changes can also change distances while preserving decodability. A faithful meaningful *compact* representation is the issue. Noninjective logical actions (e.g. distinct states closing into the terminal state) cannot all be rotations on a faithful embedding. Proof irrelevance identifies proofs of the same proposition logically; the intended geometry is of derivations and states, not proof objects modulo kernel equality. Even proof path length depends on available lemmas/macros and chosen costs.

An exact analogue of transfer is a typed interpretation F on contexts/states and a map of actions a -> b (possibly a target subproof rather than one action), with a commuting diagram where defined:
    
    F(T_a(s)) = T_b(F(s))

Terminal states and outstanding obligations must be preserved. Kernel certification is required for exact transport. If target paths simulating source edges have bounded length k, directed shortest-path costs satisfy a corresponding upper bound; two-way bounded simulation gives a bi-Lipschitz comparison in that chosen calculus. Isometries require stronger conditions. There is no reason to assume every theory pair has such a map. A continuous embedding approximating these relations does not establish a semantic interpretation. Undecidability of general theorem proving prevents a universal always-terminating discovery-or-refutation procedure.

## What Plato's Key actually establishes

[Cheng et al., Plato's Key (2026), §3–5](https://arxiv.org/html/2612.33762v1), [official code](https://github.com/HazyResearch/platos-key).

Paired activation anchors are obtained from the *same* training inputs in frozen networks. A centered, uniformly scaled semi-orthogonal SVD map is fit without retraining either network. The decisive test is an intervention: a transplanted hidden activation from an unseen entity changes the recipient's answer. Median raw transfer 40.3%, within-model 56.5%; median per-pair relative retention 72.5%. Composition retention 97.9% with common training anchors, 73.3% on disjoint anchors. The work concerns factual recall, not multistep reasoning. Disjoint mathematical domains do not automatically supply paired inputs analogous to the paper's anchors.

[Huh et al., Platonic Representation Hypothesis (2024)](https://proceedings.mlr.press/v235/huh24a.html) includes modalities other than language. Neural representations are useful as independently emergent coordinates, not as the arbiter of truth. [Armstrong et al., Thinking in Different Spaces (2026)](https://aclanthology.org/2026.emnlp-main.348/) reports failed cross-domain generalization of fitted maps, a caution about extrapolating beyond shared distributions. [Samoylov and Vosoughi, trajectory representations (2026)](https://aclanthology.org/2026.acl-srw.105/) provides a closer proof-action precursor, not a guarantee of general transfer.

## Falsifiable hypothesis

In a fixed proof calculus and cost model, there may exist compact representations of states and executable action proposals whose transition structures admit low-complexity alignment across independently sampled mathematical domains. Alignments learned/fitted on training correspondences must improve *kernel-certified* proof construction on disjoint theorem families versus strong nonlearned controls under matched budgets. Exact transport is a stronger, separate claim requiring a certified interpretation. A similarity plot or mapping fitted on the test states does not count.

## Proposed experiment

- Collect actual elaborated Lean states: ordered goals, application/binder/let nodes, binding/dependency edges, constants, inferred types, local definitions, instances and universe/metavariable scope. Alpha-normalize; use declared transparency rules. Structural hashing is a candidate filter, not semantic equality; use contextual type checks/definitional equality and explicit dependent-telescope substitutions.
- Deterministic descriptors: graph motifs, typed subtree counts, dependency structure, optional spectral features. Compare lossless exact syntax/graph matching, identity, data-derived Procrustes/SVD, symbolic mapping search, shared encoder, and separate learned encoders. Keep the mathematical kernel and generators identical. Deterministic fitting of a map on anchors is still fitting, even without a neural network.
- Calibration anchors must be independent of held-out target answers and complete proof traces: e.g. paired generic proof-state roles and neutral calculus transitions, matched on type/operation without assigning a semantic bridge. Such generic anchors may reveal only the shared Lean calculus; separately test theory-specific actions and check whether transfer exceeds generic tactic-label matching. Freeze entire theorem/bridge families before fitting. Track effective anchor rank, held-out residuals, and identifiability on orthogonal complements.
- Positive controls: known dual/syntax translations; these do not test unknown bridges. More demanding domain pairs: equivalence relations/partitions versus graph connected components; source orbit partitions versus graph/quotient structure; divisibility versus principal ideals. Do not feed the known interpretation or target theorem into the search. Freeze source proofs/target goals; use a preregistered grammar of type-correct candidate correspondences and unrelated alternatives. Explicit known transport is an oracle upper bound and baseline. These are known mathematical relationships used as blinded recovery tests, not claims of discovery of a new theorem.
- Hard negatives: F2 versus F3 can have superficially similar structural expressions but different truth; wrong directions, unmatched assumptions, and invalid typed mappings. Include random rotations, shuffled anchors within nuisance strata, wrong donor, same tactic-label and size/length controls. Hold out entire theorem families and action compositions; assess transitive A->B->C on disjoint anchors.
- Intervene before actions are executed. Rank untried candidate actions by transported direction or action representation, with equal symbolic filters, candidate generation, time/heartbeat budgets. Previewing successor states is execution and must be charged. Audit resulting proof terms for leakage from held-out theorem, aliases and simp/aesop dependencies. Measure solved goals, successful proof transport, calls to first proof, candidate coverage, total elapsed time including encoding/calibration/verification and amortization. Distinguish lack of candidate coverage from ranking errors.
- If geometry is useful, test whether a potential L on states induces productive directions and whether symbolic actions approximate its descent. Do not presume all actions decrease L: intermediate lemmas/induction can expand the obligations; cycles forbid strict descent around all edges. Compare with exact graph distance to terminal in fully enumerated bounded state spaces, which is an oracle not a generally computable heuristic.

## Decision

First test a deterministic typed transition representation alongside learned alternatives on held-out cross-domain proofs. Do not invest further in geometry imposed solely by known duality, or present the restricted exact certificate experiment as evidence of all-mathematics geometry. No new experimental runs in this council.

## Deterministic behavioral geometry and dimension

A more principled non-neural representation is the continuation matrix H indexed by state s and finite fully specified action word w, with H[s,w]=1 iff executing w from s reaches verified closure, and 0 otherwise (including a defined invalid sink). For its exact full version, equivalent rows have identical accepted continuation languages. In the linear span of row functions, the shift induced by action a acts as h_s(w) -> h_s(aw)=h_{T_a(s)}(w). If the full matrix has finite rank d, this realizes the acceptance behavior by a d-dimensional linear state representation; any exact linear realization must have dimension at least rank H by factorization. This is the classical linear/weighted automata realization viewpoint, not claimed novel. A finite fully enumerated closed action graph gives an exact instance; rank of a sampled/truncated continuation matrix is only a lower bound and evidence, not proof about arbitrary Lean. It gives an objective research target for compression and can be compared across domains after a certified action translation. Avoid assuming that the resulting linear geometry is Euclidean-isometric, gradient-like, or cheaper to discover.

For an isometry diagnostic before fitting the map on matched held-out points, centered Gram matrices G=-0.5 J D^2 J must agree up to a common positive scale; this is also sufficient for an affine similarity between the spanned configurations. Require type/size-matched permutation nulls and independent pair labels.

For unknown bridge discovery without hand-paired objects, use a shared typed meta-language to generate separately verified probes of operation laws (identity, associativity, inverse, order, composition, etc.) in both domains. Unproved probes are unknown. Search for compatible typed term/constant interpretations from their fingerprints, certify required axiom images, then freeze the interpretation before testing new goals. The fingerprints may exploit generic logic, so evaluate actual transfer of domain-specific lemmas separately from generic tactic skeletons. A more open-ended stage can hide the intended relation entirely, use independent theorem statements and source proof shapes from unrelated real modules, and synthesize typed holes with a single consistent symbol map across several source lemmas. Successful kernel-checked target closures after that map is frozen, not just fitting an existing theorem, are the functional endpoint.

### Exact fixed-dimension obstruction

For each N, choose N distinct goals consisting of right-nested conjunctions of True. In the fixed strategy using only the deterministic action a = apply `constructor` to the first open goal, a goal with i leaves closes after k_i=2i−1 applications (each internal conjunction and each True leaf requires one constructor). The k_i are strictly increasing. If terminal states absorb extra applications, H[s_i,a^{k_j}] is the triangular matrix with entry 1 iff j>=i. If extra applications are rejected, it is the identity matrix. Either has rank N. Therefore no uniform fixed-dimensional exact linear realization of this full continuation behavior exists, even on this elementary family. This does not exclude nonlinear encodings, restricted action/goal fragments, approximate predictive representations, or variable/compositional dimensions. This is a mathematical argument about the specified action calculus, not a new Lean CI experiment.

Background: [Balle and Mohri, Spectral Learning of General Weighted Automata (2012)](https://borjaballe.github.io/papers/nips12.pdf) and [Balle, Panangaden and Precup, Singular Value Automata and Approximate Minimization (2019)](https://arxiv.org/abs/1711.05994).
