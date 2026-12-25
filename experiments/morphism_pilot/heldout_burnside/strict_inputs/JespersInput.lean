import Mathlib

universe u

namespace JespersInput

/-! Independent input specification for Jespers et al., arXiv:2606.27056v2.
The extra universal quantifier over equational subclasses is a separately
specified stronger interpretation, not attributed as the authors' intended scope.
The term signature is the four local operations used in Proposition 3.26.
The global inverse coordinates witness bijectivity, not extra term symbols. -/

structure Ops (X : Type u) where
  sigma : X → X → X
  tau : X → X → X
  sigmaInv : X → X → X
  tauInv : X → X → X
  rinv1 : X → X → X
  rinv2 : X → X → X

namespace Ops

def switch (o : Ops X) (p : X × X) : X × X :=
  (o.sigma p.1 p.2, o.tau p.1 p.2)

def switchInv (o : Ops X) (p : X × X) : X × X :=
  (o.rinv1 p.1 p.2, o.rinv2 p.1 p.2)

def switch12 (o : Ops X) (p : X × X × X) : X × X × X :=
  (o.sigma p.1 p.2.1, o.tau p.1 p.2.1, p.2.2)

def switch23 (o : Ops X) (p : X × X × X) : X × X × X :=
  (p.1, o.sigma p.2.1 p.2.2, o.tau p.2.1 p.2.2)

end Ops

structure Solution (X : Type u) where
  ops : Ops X
  carrierNonempty : Nonempty X
  sigmaInv_sigma : ∀ x y, ops.sigmaInv x (ops.sigma x y) = y
  sigma_sigmaInv : ∀ x y, ops.sigma x (ops.sigmaInv x y) = y
  tauInv_tau : ∀ x y, ops.tauInv (ops.tau x y) y = x
  tau_tauInv : ∀ x y, ops.tau (ops.tauInv x y) y = x
  switchInv_switch : ∀ p : X × X, ops.switchInv (ops.switch p) = p
  switch_switchInv : ∀ p : X × X, ops.switch (ops.switchInv p) = p
  braid : ∀ p : X × X × X,
    ops.switch12 (ops.switch23 (ops.switch12 p)) =
    ops.switch23 (ops.switch12 (ops.switch23 p))

inductive Symbol where
  | sigma | tau | sigmaInv | tauInv
  deriving DecidableEq

def Symbol.interpret (o : Ops X) : Symbol → X → X → X
  | .sigma => o.sigma
  | .tau => o.tau
  | .sigmaInv => o.sigmaInv
  | .tauInv => o.tauInv

inductive Term where
  | var : Nat → Term
  | app : Symbol → Term → Term → Term
  deriving DecidableEq

def Term.eval (o : Ops X) (v : Nat → X) : Term → X
  | .var n => v n
  | .app s a b => s.interpret o (Term.eval o v a) (Term.eval o v b)

structure Identity where
  lhs : Term
  rhs : Term

def Satisfies (M : Solution X) (e : Identity) : Prop :=
  ∀ v : Nat → X, e.lhs.eval M.ops v = e.rhs.eval M.ops v

abbrev Theory := Set Identity

def Models (M : Solution X) (T : Theory) : Prop :=
  ∀ e : Identity, e ∈ T → Satisfies M e

def FiniteModelGeneration (T : Theory) : Prop :=
  ∀ e : Identity,
    (∃ (X : Type u) (M : Solution X), Models M T ∧ ¬ Satisfies M e) →
    ∃ (Y : Type u) (N : Solution Y),
      Finite Y ∧ Models N T ∧ ¬ Satisfies N e

def UnrestrictedFiniteModelGeneration : Prop :=
  FiniteModelGeneration.{u} (∅ : Theory)

def AllEquationalSubclassesFiniteGeneration : Prop :=
  ∀ T : Theory, FiniteModelGeneration.{u} T

def ArbitraryEquationalSubvarietyCounterexample : Prop :=
  ∃ (T : Theory) (e : Identity) (X : Type u) (M : Solution X),
    Infinite X ∧ Models M T ∧ ¬ Satisfies M e ∧
      (∀ (Y : Type u) (N : Solution Y), Finite Y → Models N T → Satisfies N e)

structure GroupLaw (X : Type u) where
  op : X → X → X
  unit : X
  inv : X → X
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  unit_op : ∀ x, op unit x = x
  op_unit : ∀ x, op x unit = x
  inv_op : ∀ x, op (inv x) x = unit
  op_inv : ∀ x, op x (inv x) = unit

structure SkewBrace (X : Type u) where
  additive : GroupLaw X
  circle : GroupLaw X
  commonUnit : additive.unit = circle.unit
  compat : ∀ a b c,
    circle.op a (additive.op b c) =
      additive.op (additive.op (circle.op a b) (additive.inv a)) (circle.op a c)

namespace SkewBrace

def lambda (B : SkewBrace X) (a b : X) : X :=
  B.additive.op (B.additive.inv a) (B.circle.op a b)

def canonicalSwitch (B : SkewBrace X) (a b : X) : X × X :=
  let c := B.lambda a b
  (c, B.circle.op (B.circle.op (B.circle.inv c) a) b)

end SkewBrace
end JespersInput
