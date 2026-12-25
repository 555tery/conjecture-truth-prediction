# Longer-term research plan: general conjecture truth prediction

The repository's current central question is [probability-guided theory morphism discovery for Lean](MORPHISM_RESEARCH_PLAN.md). This document preserves the original broader conjecture-evaluation direction as a separate longer-term investigation.

## 1. Target and semantics

For a fixed mathematical interpretation M and a closed proposition H, define a learned epistemic estimate pθ(H | M, E) ∈ [0,1], where E represents the available evidence. It is not a claim that mathematical truth itself is random. The initial benchmark uses propositions with established truth values and trusted ground truth. For abstract structures, the ambient definitions and quantifiers must be explicit. A universally quantified claim refuted by one counterexample receives label false; the failure of a proof search does not.

Input: elaborated Lean 4 proposition, canonical structural representation, relevant definitions and explicit assumptions. Strip theorem identifiers, filenames, proof bodies, comments, statements of solution status and resolution dates from model-visible fields. A LaTeX frontend may be useful later; evaluate autoformalization fidelity independently, since a model should not answer a different statement.

Output: p and 1−p, calibrated on held-out data. Offer abstention or an uncertainty flag when confidence is low. A binary output does not certify anything.

## 2. Logical coherence

- Negation: enforce exact complementarity p(¬H)=1−p(H) by canonical handling of outer negations and a sigmoid head (or antisymmetric logit). This wrapper must share the same calibrated p for a proposition and its negation.
- Alpha-equivalence and certified equivalence: equivalent propositions should receive equal probabilities. Canonicalize bound variables and elaborated syntax where sound; use certified logical equivalence pairs and measure discrepancies for other transformations.
- Implication: where H ⇒ K is established in the fixed context, require p(H)≤p(K). Train with a hinge penalty for known violations; measure residual errors. Pairwise penalties alone do not guarantee global coherence.
- Conjunction: test Fréchet bounds max(0,p(H)+p(K)−1)≤p(H∧K)≤min(p(H),p(K). A coherence layer over a finite verified implication/Boolean graph could project predicted beliefs onto feasible constraints.
- Investigate a more ambitious distribution over interpretations or consistent complete extensions of a fixed theory, or approximate logical-induction constraints. Do not equate this with a universal decision procedure; logical equivalence and truth are not generally computable.

A potential method is a lightweight frozen language/Lean encoder followed by a scalar classifier. Train with binary cross-entropy, optional verified equivalence/implication losses, and temperature scaling or isotonic calibration on a disjoint validation set. Compare against bag-of-tokens classifiers, zero-shot/verdict-logit baselines, fine-tuned encoders, and graph-based encoders of Lean syntax. No proof-generation objective is required in the primary experiment; proof and counterexample artifacts remain label evidence.

## 3. Independence versus unknown

Assuming consistency of theory T, the metamathematical states are provable in T, refutable in T, or independent of T. Lack of a known proof is not evidence of independence. A separate head trained on genuinely verified metatheoretic labels may estimate this status; defer it until sufficient evidence exists. Independence from T does not itself assign a third truth value in a particular classical model of T. Avoid conflating semantics, provability, and uncertainty. Record axiom sets; disambiguate conditional results.

## 4. Experiments

The [prior-art review](PRIOR_ART_REVIEW.md) identifies ETP and Topaz as direct existing classifiers. The first pilot will reproduce existing results, then test both-endpoint equivalence-class holdouts and higher-order transfer. A separate broad Lean track uses audited natural disproofs and held-out theorem families. Binary conjecture prediction itself is not a novelty claim.

1. Build a small auditable dataset of statement/negation pairs from Lean proofs, explicitly verified false statements and source-linked real conjectures with resolved outcomes. Keep provenance metadata unavailable during prediction.
2. Establish naive majority and 0.5 baselines; evaluate text n-grams, a frozen encoder, and direct predictions from available pretrained models. Label the model and revision.
3. Enforce negation complementarity on all supported inputs; add equivalence/implication pairs and report independent ablations, including lexical and canonical-input controls.
4. Evaluate held-out mathematical families, source-document groups, and temporally separated historical conjectures. Neither original theorem nor its altered/negated/paraphrased variants may cross train/test.
5. For genuinely open problems, log preregistered predictions, context, model revision and date. Label remains unknown until a valid resolution; report these separately from accuracy.

Metrics: accuracy and balanced accuracy, AUROC, Brier score, negative log-likelihood, reliability bins and expected calibration error, confidence/coverage tradeoff, negation/equivalence/implication violation rates. Provide group bootstrap intervals and domain breakdowns. Compare computational latency/cost, especially statement-only inference. Guard against memorization of famous conjectures, source fingerprints, synthetic mutation shortcuts and distribution shifts.

## 5. Milestones

- M0: research question, source provenance and benchmark plan (this commit).
- M1: small checked data pipeline, grouped splits and lexical baselines.
- M2: frozen encoder and classifier head, calibrated predictions and coherence tests.
- M3: stronger real-conjecture, held-out family and temporal evaluations.
- M4: compare logical constraints and model variants; publish reproducible positive or negative results if justified.

CPU-friendly experimentation and CI-based verification are initial priorities. Do not assume GitHub hosted runners provide free accelerators or unlimited compute. Heavy training only after a cost/resource plan and a credible baseline.
