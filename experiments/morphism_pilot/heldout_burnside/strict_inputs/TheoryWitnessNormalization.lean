import Mathlib

universe u v

namespace TheoryWitnessNormalization

variable (E : Type v) (C : Type u → Type u)
variable (sat : ∀ X : Type u, C X → E → Prop)

def Models (X : Type u) (M : C X) (T : Set E) : Prop :=
  ∀ e : E, e ∈ T → sat X M e

def theory (X : Type u) (M : C X) : Set E := {e | sat X M e}

def finiteClosure (X : Type u) (M : C X) : Set E :=
  {e | ∀ (Y : Type u) (N : C Y), Finite Y → Models E C sat Y N (theory E C sat X M) → sat Y N e}

def Counterexample : Prop :=
  ∃ (T : Set E) (e : E) (X : Type u) (M : C X),
    Infinite X ∧ Models E C sat X M T ∧ ¬ sat X M e ∧
      (∀ (Y : Type u) (N : C Y), Finite Y → Models E C sat Y N T → sat Y N e)

theorem counterexample_iff_maximal : Counterexample E C sat ↔
    ∃ (e : E) (X : Type u) (M : C X), Infinite X ∧ ¬ sat X M e ∧ e ∈ finiteClosure E C sat X M := by
  constructor
  · rintro ⟨T, e, X, M, hInf, hModel, hNot, hFinite⟩
    refine ⟨e, X, M, hInf, hNot, ?_⟩
    intro Y N hY hN
    apply hFinite Y N hY
    intro e' he'
    exact hN e' (hModel e' he')
  · rintro ⟨e, X, M, hInf, hNot, hFinite⟩
    refine ⟨theory E C sat X M, e, X, M, hInf, ?_, hNot, hFinite⟩
    intro e' he'
    exact he'

theorem counterexample_iff_closure : Counterexample E C sat ↔
    ∃ (X : Type u) (M : C X), Infinite X ∧ ¬ (finiteClosure E C sat X M ⊆ theory E C sat X M) := by
  rw [counterexample_iff_maximal E C sat]
  constructor
  · rintro ⟨e, X, M, hInf, hNot, he⟩
    refine ⟨X, M, hInf, ?_⟩
    intro hSubset
    exact hNot (hSubset he)
  · rintro ⟨X, M, hInf, hNotSubset⟩
    classical
    have hExists : ∃ e : E, e ∈ finiteClosure E C sat X M ∧ e ∉ theory E C sat X M := by
      by_contra hNo
      apply hNotSubset
      intro e he
      by_contra hn
      exact hNo ⟨e, he, hn⟩
    obtain ⟨e, he, hn⟩ := hExists
    exact ⟨e, X, M, hInf, hn, he⟩

theorem fromClosure (h : ∃ (X : Type u) (M : C X),
    Infinite X ∧ ¬ (finiteClosure E C sat X M ⊆ theory E C sat X M)) : Counterexample E C sat :=
  (counterexample_iff_closure E C sat).mpr h

#print axioms counterexample_iff_maximal
#print axioms counterexample_iff_closure
#print axioms fromClosure

end TheoryWitnessNormalization
