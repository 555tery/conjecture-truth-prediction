import Mathlib

universe u v

namespace TheoryWitnessNormalization

variable {E : Type v} {C : Type u → Type u}
variable (sat : ∀ {X : Type u}, C X → E → Prop)

def Models {X : Type u} (M : C X) (T : Set E) : Prop :=
  ∀ e : E, e ∈ T → sat M e

def theory {X : Type u} (M : C X) : Set E := {e | sat M e}

def finiteClosure {X : Type u} (M : C X) : Set E :=
  {e | ∀ (Y : Type u) (N : C Y), Finite Y → Models sat N (theory sat M) → sat N e}

def Counterexample : Prop :=
  ∃ (T : Set E) (e : E) (X : Type u) (M : C X),
    Infinite X ∧ Models sat M T ∧ ¬ sat M e ∧
      (∀ (Y : Type u) (N : C Y), Finite Y → Models sat N T → sat N e)

theorem maximal_iff : Counterexample sat ↔
    ∃ (e : E) (X : Type u) (M : C X), Infinite X ∧ ¬ sat M e ∧ e ∈ finiteClosure sat M := by
  constructor
  · rintro ⟨T, e, X, M, hInf, hModel, hNot, hFinite⟩
    refine ⟨e, X, M, hInf, hNot, ?_⟩
    intro Y N hY hN
    apply hFinite Y N hY
    intro e' he'
    exact hN e' (hModel e' he')
  · rintro ⟨e, X, M, hInf, hNot, hFinite⟩
    refine ⟨theory sat M, e, X, M, hInf, ?_, hNot, hFinite⟩
    intro e' he'
    exact he'

theorem closure_iff : Counterexample sat ↔
    ∃ (X : Type u) (M : C X), Infinite X ∧ ¬ (finiteClosure sat M ⊆ theory sat M) := by
  rw [maximal_iff]
  constructor
  · rintro ⟨e, X, M, hInf, hNot, he⟩
    refine ⟨X, M, hInf, ?_⟩
    intro hSubset
    exact hNot (hSubset he)
  · rintro ⟨X, M, hInf, hNotSubset⟩
    classical
    have hExists : ∃ e : E, e ∈ finiteClosure sat M ∧ e ∉ theory sat M := by
      by_contra hNo
      apply hNotSubset
      intro e he
      by_contra hn
      exact hNo ⟨e, he, hn⟩
    obtain ⟨e, he, hn⟩ := hExists
    exact ⟨e, X, M, hInf, hn, he⟩

theorem fromClosure (h : ∃ (X : Type u) (M : C X),
    Infinite X ∧ ¬ (finiteClosure sat M ⊆ theory sat M)) : Counterexample sat :=
  (closure_iff sat).mpr h

#print axioms maximal_iff
#print axioms closure_iff
#print axioms fromClosure

end TheoryWitnessNormalization
