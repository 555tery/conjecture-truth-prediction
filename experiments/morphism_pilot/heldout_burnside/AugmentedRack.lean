import Mathlib.Algebra.Quandle
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Tactic.Group

namespace AugmentedRack

variable {G T : Type*} [Group G] [MulAction G T]

def rackOf (p : T → G) (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹) : Rack T where
  act x y := p x • y
  invAct x y := (p x)⁻¹ • y
  left_inv x y := inv_smul_smul (p x) y
  right_inv x y := smul_inv_smul (p x) y
  self_distrib := by
    intro x y z
    change p x • (p y • z) = p (p x • y) • (p x • z)
    rw [hp (p x) y]
    calc
      p x • (p y • z) = (p x * p y) • z := (mul_smul (p x) (p y) z).symm
      _ = ((p x * p y * (p x)⁻¹) * p x) • z :=
        congrArg (fun g : G => g • z) (by group)
      _ = (p x * p y * (p x)⁻¹) • (p x • z) := mul_smul _ _ _

theorem freeAt (coord : T → G)
    (hc : ∀ (g : G) (z : T), coord (g • z) = g * coord z) (z : T) :
    Function.Injective (fun g : G => g • z) := by
  intro g h hgh
  have he := congrArg coord hgh
  rw [hc g z, hc h z] at he
  exact mul_right_cancel he

def faithfulOfCoord [Nonempty T] (coord : T → G)
    (hc : ∀ (g : G) (z : T), coord (g • z) = g * coord z) : FaithfulSMul G T where
  eq_of_smul_eq_smul h := freeAt coord hc (Classical.choice (inferInstance : Nonempty T)) (h _)

def translation (p : T → G) (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (x : T) : Equiv.Perm T :=
  @Rack.act' T (rackOf p hp) x

theorem translation_eq (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹) (x : T) :
    translation p hp x = MulAction.toPermHom G T (p x) :=
  Equiv.ext (fun _ => rfl)

theorem translation_pow (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (x : T) (n : ℕ) (hn : p x ^ n = 1) :
    translation p hp x ^ n = 1 := by
  rw [translation_eq p hp x, ← map_pow, hn, map_one]

theorem closure_eq_range (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (hgen : Subgroup.closure (Set.range p) = ⊤) :
    Subgroup.closure (Set.range (translation p hp)) = (MulAction.toPermHom G T).range := by
  have hrange : Set.range (translation p hp) =
      (MulAction.toPermHom G T) '' Set.range p := by
    ext σ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨p x, ⟨x, rfl⟩, (translation_eq p hp x).symm⟩
    · rintro ⟨g, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, translation_eq p hp x⟩
  rw [hrange, ← MonoidHom.map_closure, hgen]
  ext σ
  constructor
  · rintro ⟨g, _, h⟩
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨g, by simp, h⟩

noncomputable def innerIso [FaithfulSMul G T] (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (hgen : Subgroup.closure (Set.range p) = ⊤) :
    G ≃* ↥(Subgroup.closure (Set.range (translation p hp))) := by
  rw [closure_eq_range p hp hgen]
  exact Equiv.Perm.subgroupOfMulAction G T

end AugmentedRack

#print axioms AugmentedRack.rackOf
#print axioms AugmentedRack.freeAt
#print axioms AugmentedRack.faithfulOfCoord
#print axioms AugmentedRack.translation_eq
#print axioms AugmentedRack.translation_pow
#print axioms AugmentedRack.closure_eq_range
#print axioms AugmentedRack.innerIso
