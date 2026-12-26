import Mathlib

namespace Heldout
universe u

inductive GroupTerm where
  | var (i : Fin 2)
  | unit
  | mul (p q : GroupTerm)
  | inv (p : GroupTerm)
  deriving DecidableEq, Repr

def GroupTerm.eval {G : Type u} [Group G] (v : Fin 2 → G) : GroupTerm → G
  | .var i => v i
  | .unit => 1
  | .mul p q => GroupTerm.eval v p * GroupTerm.eval v q
  | .inv p => (GroupTerm.eval v p)⁻¹

def exponentCondition (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ^ (1009 : Nat) = 1

def BurnsideSeparation (uDummy : Type u) : Prop :=
  ∃ w : GroupTerm,
    (∀ (G : Type u) [Group G] [Finite G],
      exponentCondition G → ∀ v : Fin 2 → G, w.eval v = 1) ∧
    (∃ (G : Type u) (g : Group G),
      letI : Group G := g
      exponentCondition G ∧ ∃ v : Fin 2 → G, w.eval v ≠ 1)

structure YBEOps (A : Type u) where
  lam : A → A → A
  rho : A → A → A
  lamInv : A → A → A
  rhoInv : A → A → A
  invLeft : A → A → A
  invRight : A → A → A

structure IsYBE {A : Type u} (s : YBEOps A) : Prop where
  braid1 : ∀ x y z,
    s.lam (s.lam x y) (s.lam (s.rho x y) z) = s.lam x (s.lam y z)
  braid2 : ∀ x y z,
    s.rho (s.lam x y) (s.lam (s.rho x y) z) =
      s.lam (s.rho x (s.lam y z)) (s.rho y z)
  braid3 : ∀ x y z,
    s.rho (s.rho x (s.lam y z)) (s.rho y z) = s.rho (s.rho x y) z
  lamInv_lam : ∀ x y, s.lamInv x (s.lam x y) = y
  lam_lamInv : ∀ x y, s.lam x (s.lamInv x y) = y
  rhoInv_rho : ∀ x y, s.rhoInv (s.rho x y) y = x
  rho_rhoInv : ∀ x y, s.rho (s.rhoInv x y) y = x
  invLeft_forward : ∀ x y, s.invLeft (s.lam x y) (s.rho x y) = x
  invRight_forward : ∀ x y, s.invRight (s.lam x y) (s.rho x y) = y
  lam_inverse : ∀ x y, s.lam (s.invLeft x y) (s.invRight x y) = x
  rho_inverse : ∀ x y, s.rho (s.invLeft x y) (s.invRight x y) = y

inductive Op where
  | lam | rho | lamInv | rhoInv | invLeft | invRight
  deriving DecidableEq, Repr

def Op.apply {A : Type u} (s : YBEOps A) : Op → A → A → A
  | .lam => s.lam
  | .rho => s.rho
  | .lamInv => s.lamInv
  | .rhoInv => s.rhoInv
  | .invLeft => s.invLeft
  | .invRight => s.invRight

inductive Term where
  | var (i : Nat)
  | app (op : Op) (p q : Term)
  deriving DecidableEq, Repr

def Term.eval {A : Type u} (s : YBEOps A) (v : Nat → A) : Term → A
  | .var i => v i
  | .app op p q => op.apply s (Term.eval s v p) (Term.eval s v q)

abbrev Equation := Term × Term

def Satisfies {A : Type u} (s : YBEOps A) (e : Equation) : Prop :=
  ∀ v : Nat → A, e.1.eval s v = e.2.eval s v

def SatisfiesAll {A : Type u} (s : YBEOps A) (sigma : Set Equation) : Prop :=
  ∀ e : Equation, e ∈ sigma → Satisfies s e

def Target (uDummy : Type u) : Prop :=
  ∃ (sigma : Set Equation) (e : Equation),
    (∀ (A : Type u) (s : YBEOps A) [Finite A],
      Nonempty A → IsYBE s → SatisfiesAll s sigma → Satisfies s e) ∧
    (∃ (A : Type u) (s : YBEOps A),
      Nonempty A ∧ IsYBE s ∧ SatisfiesAll s sigma ∧ ¬ Satisfies s e)

end Heldout
