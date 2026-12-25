import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Basic.Finite.Defs

namespace BurnsideInput

universe u v w

def Exponent1009 (H : Type*) [Group H] : Prop :=
  ∀ h : H, h ^ (1009 : ℕ) = 1

structure Source (G : Type u) [Group G] (Q : Type v) [Group Q] where
  mark : Fin 2 → G
  generates : Subgroup.closure (Set.range mark) = ⊤
  exponentLaw : Exponent1009 G
  freeMarked :
    ∀ (H : Type w) [Group H], Exponent1009 H →
      ∀ images : Fin 2 → H, ∃! f : G →* H, ∀ i, f (mark i) = images i
  novikovAdianInfinite : Infinite G
  quotient : G →* Q
  quotientSurjective : Function.Surjective quotient
  quotientFinite : Finite Q
  quotientExponentLaw : Exponent1009 Q
  finiteFactorization :
    ∀ (H : Type w) [Group H] [Finite H], Exponent1009 H →
      ∀ f : G →* H, ∃ q : Q →* H, q.comp quotient = f

end BurnsideInput
