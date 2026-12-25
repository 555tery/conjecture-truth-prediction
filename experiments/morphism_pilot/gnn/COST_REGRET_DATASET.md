# Cost-sensitive sibling training labels (v1)

No held-out coupled or Burnside data were read. The original, augmented-original and strict fresh family assignments remain frozen. No graph generation, training or outcome-based hyperparameter selection occurred in this audit.

## Predeclared deterministic baseline
A child that has already survived the common exact local filter is entered. Choose the unresolved source symbol with the least index. Eagerly test every candidate in its declared finite domain using the local-support/nondegeneracy filter. Recursively visit surviving candidates in ascending grammar order until one fully mapped admissible witness is reached, or the branch exhausts. The same rule is used for every presentation, family and split. There is no oracle choice or optimal-path computation.

For a surviving entry, count `c = number of surviving states expanded (terminal included) + number of local-filter calls on newly generated child candidates`. Entry prefilter is already sunk at its parent frontier, so excluded from this marginal branch cost. The score is an exact deterministic integer work proxy, not timing. Also record local-table membership probes, nondegeneracy checks, terminal visits, and prefilter cost separately. For a rejected entry the marginal branch cost is zero because the common filter already eliminated it; it never enters a regret pair.

Let `h=1` for a reachable witness and `h=0` for complete failure. For h=1 the fixed baseline stops at first witness, yielding `firstWitnessCost`; for h=0 it exhausts, yielding `failedExhaustCost`. All 84,825 state outcomes and 540 root outcomes were independently recomputed, with exact agreement to earlier labels; 847 representative surviving states additionally replayed by an uncached literal recursion and matched every cost component. Memoization accelerates computation of labels but is not assumed to reduce the counted search work.

## Regret target
For two independent sibling branches i,j with their fixed descendant search costs, the marginal two-branch order costs under stop-on-first-success are
`C(i,j)=c_i+(1-h_i)c_j` and `C(j,i)=c_j+(1-h_j)c_i`.
Therefore their order regret difference is
`Δ = h_j c_i - h_i c_j`.
If Δ>0 prefer j, if Δ<0 prefer i, and if Δ=0 there is no preference. Mixed success/failure pairs have weights equal to the failed subtree cost; two successful branches can be ordered by first-witness cost. Two failed branches have no order preference under this model. Use pairwise loss weighted by |Δ| or explicitly predeclared group-normalized weights, not test-tuned weights. This is a fixed-policy local regret proxy: if future learned search changes descendant policies/costs, the target need not equal the counterfactual global-optimal search ordering. No probability/calibration claim follows.

The pair exports contain only nonzero Δ pairs in each named policy's train split; validation/test state costs and frontier coverage metadata are for evaluator diagnostics only. A graph may be in more than one parent frontier; pairs/presentations are correlated, not independent samples. Train normalization should use graphs actually selected for training.

## Coverage
- 84,825 states total; 34,114 common-filter survivors (28,225 hit / 5,889 failed).
- 115,242 observed parent-and-next-symbol groups; observed survivor memberships 67,675 of 208,344 possible survivors. 78,337 groups have complete surviving-domain coverage (many empty/singleton); 3,603 complete groups contain ≥2 survivors.
- 99,373 observed survivor pairs, 14,848 nonzero regret: 12,859 hit-vs-fail and 1,989 unequal-cost hit-vs-hit. 84,525 ties.
- 2,620 informative groups, of which 571 have complete surviving-domain coverage; 1,953 nonzero pairs in complete surviving domains. Others are sampled observed subsets, not exhaustive frontier oracles.

| Policy | Train regret rows | In complete survivor domains |
|---|---:|---:|
| original | 2,000 | 943 |
| augmented-original | 4,265 | 1,622 |
| fresh-expanded-strict | 6,977 | 807 |
| fresh-composition-heldout | 2,000 | 943 |

Cost distributions and precise hashes are in COST_REGRET_MANIFEST.json. The rare failed-subtree tail matters: category max 3,025 compared with median15; constructor max1,693 vs median13. This motivates cost-weighted ranking without claiming observed runtime gains.

## Reproduction and deliverables
From the existing source metadata and exact sibling/filter manifests:
`python baseline-cost-regret.py BASE OUT`
- state-baseline-costs.jsonl.gz: all exact observed state costs and hit/failed flags, split assignments, work components.
- frontier-baseline-costs.jsonl.gz: group children with exact observed costs, coverage and counts.
- regret-train-POLICY.jsonl.gz: nonzero pair targets only in that policy's train split.
- COST_REGRET_MANIFEST.json: counts, distributions, hashes and definitions.

No labels for unobserved survivor candidates are emitted. Complete surviving-domain coverage allows exact comparison of the available sibling oracle, not a claim that the chosen fixed descendant policy is globally optimal.
