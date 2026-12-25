import Mathlib

namespace AugmentedRack

theorem chart_separation_iff {X G T I J : Type*} [Nonempty X] [Nonempty I]
    (e : X × G ≃ T) (K : I → Type*) (R : J → Type*)
    (pi : ∀ i, G → K i) (q : ∀ j, T → R j)
    (hforward : ∀ i, ∃ j, ∀ x y g h,
      q j (e (x,g)) = q j (e (y,h)) → x = y ∧ pi i g = pi i h)
    (hback : ∀ j, ∃ i, ∀ x g h, pi i g = pi i h →
      q j (e (x,g)) = q j (e (x,h))) :
    (∀ a b : T, a ≠ b → ∃ j, q j a ≠ q j b) ↔
    (∀ g h : G, g ≠ h → ∃ i, pi i g ≠ pi i h) := by
  constructor
  · intro hsep g h hne
    let x := Classical.choice (inferInstance : Nonempty X)
    have he : e (x,g) ≠ e (x,h) := by
      intro heq
      exact hne (congrArg Prod.snd (e.injective heq))
    obtain ⟨j,hj⟩ := hsep _ _ he
    obtain ⟨i,hi⟩ := hback j
    exact ⟨i, fun heq => hj (hi x g h heq)⟩
  · intro hsep a b hne
    obtain ⟨⟨x,g⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨y,h⟩,rfl⟩ := e.surjective b
    by_cases hxy : x = y
    · have hgh : g ≠ h := by
        intro hh
        exact hne (by rw [hxy, hh])
      obtain ⟨i,hi⟩ := hsep g h hgh
      obtain ⟨j,hj⟩ := hforward i
      exact ⟨j, fun heq => hi (hj x y g h heq).2⟩
    · let i := Classical.choice (inferInstance : Nonempty I)
      obtain ⟨j,hj⟩ := hforward i
      exact ⟨j, fun heq => hxy (hj x y g h heq).1⟩
#print axioms chart_separation_iff
end AugmentedRack
