import Mathlib.Tactic.Group

namespace MorphismPilot

structure RackPresentation (A : Type*) where
  act : A → A → A
  undo : A → A → A
  left_inverse : ∀ x y, undo x (act x y) = y
  right_inverse : ∀ x y, act x (undo x y) = y
  self_distributive : ∀ x y z, act x (act y z) = act (act x y) (act x z)

theorem rackNested {A : Type*} (R : RackPresentation A) (a b c d : A) :
    R.act a (R.act b (R.act c d)) =
      R.act (R.act a b) (R.act (R.act a c) (R.act a d)) := by
  rw [R.self_distributive a b (R.act c d), R.self_distributive a c d]

section
variable {G : Type*} [Group G]

def bridge0 : RackPresentation G where
  act := fun x y => (((x)⁻¹ * y) * x)
  undo := fun x y => ((x * y) * (x)⁻¹)
  left_inverse := by intros; group
  right_inverse := by intros; group
  self_distributive := by intros; group

theorem transported0 (a b c d : G) :
    (((a)⁻¹ * (((b)⁻¹ * (((c)⁻¹ * d) * c)) * b)) * a) = ((((((a)⁻¹ * b) * a))⁻¹ * ((((((a)⁻¹ * c) * a))⁻¹ * (((a)⁻¹ * d) * a)) * (((a)⁻¹ * c) * a))) * (((a)⁻¹ * b) * a)) :=
  rackNested (bridge0 : RackPresentation G) a b c d

#print axioms transported0

def bridge1 : RackPresentation G where
  act := fun x y => ((x * (y)⁻¹) * x)
  undo := fun x y => ((x * (y)⁻¹) * x)
  left_inverse := by intros; group
  right_inverse := by intros; group
  self_distributive := by intros; group

theorem transported1 (a b c d : G) :
    ((a * (((b * (((c * (d)⁻¹) * c))⁻¹) * b))⁻¹) * a) = ((((a * (b)⁻¹) * a) * (((((a * (c)⁻¹) * a) * (((a * (d)⁻¹) * a))⁻¹) * ((a * (c)⁻¹) * a)))⁻¹) * ((a * (b)⁻¹) * a)) :=
  rackNested (bridge1 : RackPresentation G) a b c d

#print axioms transported1

def bridge2 : RackPresentation G where
  act := fun x y => ((x * y) * (x)⁻¹)
  undo := fun x y => (((x)⁻¹ * y) * x)
  left_inverse := by intros; group
  right_inverse := by intros; group
  self_distributive := by intros; group

theorem transported2 (a b c d : G) :
    ((a * ((b * ((c * d) * (c)⁻¹)) * (b)⁻¹)) * (a)⁻¹) = ((((a * b) * (a)⁻¹) * ((((a * c) * (a)⁻¹) * ((a * d) * (a)⁻¹)) * (((a * c) * (a)⁻¹))⁻¹)) * (((a * b) * (a)⁻¹))⁻¹) :=
  rackNested (bridge2 : RackPresentation G) a b c d

#print axioms transported2

end
end MorphismPilot
