# Fixed source-to-target challenge

Input contains only the two mathematical signatures, their ordinary laws, the source theorem premise, and the target proposition. The output must provide the missing proof and constructions. No candidate witness is prescribed.

## Source theory

Groups in the signature `mul, inv, unit` (associativity, two identity laws, two inverse laws). A group word uses two variables and the group operations. Fix the positive integer n = 1009. An exponent condition on a group is x^n = 1 for every element x.

The allowed source premise P is the following precise separation fact:
There exists a two-variable group word w such that for every finite group G satisfying the exponent condition and every valuation of its two variables in G, w evaluates to the group identity. There exists a group H satisfying the same exponent condition and a valuation of the two variables in H for which w does not evaluate to the group identity.

P is a declared **hypothesis**, not a proved theorem in this input. The intended source theorem justification outside the transfer experiment is the infinitude of the relatively free two-generator Burnside group of exponent 1009 (Novikov–Adian) and finiteness of the universal finite two-generator quotient of that exponent (restricted Burnside theorem, Zelmanov). No word or witness construction is supplied.

## Target theory

A nonempty carrier A has six binary operations, denoted lam, rho, lamInv, rhoInv, invLeft, invRight.

The first two form the components of a switch r(x,y) = (lam(x,y),rho(x,y)). The next two are the inverses of the fibre maps lam(x,-) and rho(-,y). The last two are the components of r^{-1}. The eleven defining equations appear in Input.lean and signature.json: three braid-component equations, four fibre inverse equations, and four switch inverse equations.

A target term is any finite tree over these six binary operations and variables indexed by natural numbers. A target equation is a pair of terms. S(A,e) means e holds under every valuation into A. For any set Sigma of equations, M(Sigma) is the class of nonempty models of the eleven defining equations that satisfy every e in Sigma; Sigma may be infinite.

**Target T:** there exist a set Sigma of target equations and another target equation e such that
1. all finite members of M(Sigma) satisfy e;
2. some member of M(Sigma) does not satisfy e.

Produce a proof of P → T and identify the mathematical interpretation enabling it. An explicit target model, the equations defining M(Sigma), and the separating identity must all occur in the certificate. No presumed failure for the unrestricted ambient class is part of T. No finite axiomatizability requirement is imposed.

## Permitted context

For the primary arm, use this folder's Input.lean and signature.json only, plus pre-announced standard library facts and generic algebra/proof search rules. Optional context definitions in Context.md are available only in the labelled context-enabled arm. Definitions do not prescribe any map, carrier, target subvariety, or translated law.

The solver must record a reproducible candidate-generation trace and every premise; forbid externally retrieved answers, pre-existing solution code, and benchmark-specific candidate seeding. A failure at a bounded budget is unknown, not a proof of impossibility. Prior familiarity or manually authored mathematical bridge is not autonomous discovery. Candidate certification and search provenance are separately scored. 
