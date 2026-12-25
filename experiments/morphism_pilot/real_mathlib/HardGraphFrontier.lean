import Mathlib

namespace HardGraphFrontier

def source : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro u h; exact h rfl⟩

def target : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (u.val < 4 ↔ v.val < 4)
  symm := ⟨by intro u v h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

def injectFour : Fin 4 ↪ Fin 7 where
  toFun x := ⟨x.val, by omega⟩
  inj' := by
    intro x y h
    have hv : x.val = y.val := congrArg (fun z : Fin 7 => z.val) h
    exact Fin.ext hv

def witness : source →g target where
  toFun := injectFour
  map_rel' := by
    intro u v huv
    change u ≠ v at huv
    change injectFour u ≠ injectFour v ∧
      ((injectFour u).val < 4 ↔ (injectFour v).val < 4)
    refine ⟨fun e => huv (injectFour.injective e), ?_⟩
    change u.val < 4 ↔ v.val < 4
    exact ⟨fun _ => v.isLt, fun _ => u.isLt⟩

theorem certificate (u v : Fin 4) (h : source.Reachable u v) :
    target.Reachable (injectFour u) (injectFour v) :=
  SimpleGraph.Reachable.map witness h

def preserves (f : Fin 4 → Fin 7) : Prop :=
  ∀ x y, source.Adj x y → target.Adj (f x) (f y)

theorem positive_extension (a : Fin 4) (q : Fin 7) (hq : q.val < 4) :
    ∃ f : Fin 4 → Fin 7, f a = q ∧ preserves f := by
  let s : Fin 4 := ⟨q.val, hq⟩
  let e : Fin 4 ≃ Fin 4 := Equiv.swap a s
  let f : Fin 4 → Fin 7 := fun x => injectFour (e x)
  refine ⟨f, ?_, ?_⟩
  · apply Fin.ext
    change (e a).val = q.val
    simp [e, s]
  · intro x y hxy
    change x ≠ y at hxy
    change f x ≠ f y ∧ ((f x).val < 4 ↔ (f y).val < 4)
    refine ⟨?_, ?_⟩
    · intro h
      exact hxy (e.injective (injectFour.injective h))
    · change (e x).val < 4 ↔ (e y).val < 4
      exact ⟨fun _ => (e y).isLt, fun _ => (e x).isLt⟩

theorem refutes_bad_component (a : Fin 4) (q : Fin 7) (hq : 4 ≤ q.val) :
    ¬ (∃ f : Fin 4 → Fin 7, f a = q ∧ preserves f) := by
  rintro ⟨f, h0, h⟩
  have hge (x : Fin 4) : 4 ≤ (f x).val := by
    by_cases hx : x = a
    · simpa [hx, h0] using hq
    · have hax : source.Adj a x := by
        change a ≠ x
        exact fun hax => hx hax.symm
      have hh := h a x hax
      change f a ≠ f x ∧ ((f a).val < 4 ↔ (f x).val < 4) at hh
      rw [h0] at hh
      have hn : ¬ (f x).val < 4 := by
        intro hl
        have hbad := hh.2.mpr hl
        omega
      omega
  have hf : Function.Injective f := by
    intro x y heq
    by_contra hn
    have hh := h x y hn
    change f x ≠ f y ∧ ((f x).val < 4 ↔ (f y).val < 4) at hh
    exact hh.1 heq
  let g : Fin 4 → Fin 3 := fun x => ⟨(f x).val - 4, by have := hge x; omega⟩
  have hg : Function.Injective g := by
    intro x y e
    apply hf
    apply Fin.ext
    have eq := congrArg Fin.val e
    change (f x).val - 4 = (f y).val - 4 at eq
    have hx := hge x
    have hy := hge y
    omega
  have impossible := Fintype.card_le_of_injective g hg
  norm_num at impossible

end HardGraphFrontier

#print axioms HardGraphFrontier.certificate
#print axioms HardGraphFrontier.positive_extension
#print axioms HardGraphFrontier.refutes_bad_component
