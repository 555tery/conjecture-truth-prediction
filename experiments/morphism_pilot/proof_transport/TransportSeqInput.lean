import Mathlib.Data.List.Basic
import Init.Data.Array.Lemmas

namespace TransportSeqInput

structure SeqOps (C : Type → Type) where
  mem : {α : Type} → α → C α → Prop
  map : {α β : Type} → (α → β) → C α → C β

structure Bridge {C : Type → Type} (o : SeqOps C)
    (φ : ∀ {α : Type}, C α → List α) : Prop where
  memLaw : ∀ {α : Type} (a : α) (xs : C α), a ∈ φ xs ↔ o.mem a xs
  mapLaw : ∀ {α β : Type} (f : α → β) (xs : C α), φ (o.map f xs) = (φ xs).map f

theorem transport {C : Type → Type} (o : SeqOps C)
    (φ : ∀ {α : Type}, C α → List α) (b : Bridge o φ)
    {α β : Type} {f : α → β} (hf : Function.Injective f) (a : α) (xs : C α) :
    o.mem (f a) (o.map f xs) ↔ o.mem a xs := by
  calc
    o.mem (f a) (o.map f xs) ↔ f a ∈ φ (o.map f xs) := (b.memLaw (f a) (o.map f xs)).symm
    _ ↔ f a ∈ (φ xs).map f := by rw [b.mapLaw f xs]
    _ ↔ a ∈ φ xs := List.mem_map_of_injective hf
    _ ↔ o.mem a xs := b.memLaw a xs

def arrayOps : SeqOps Array where
  mem := fun a xs => a ∈ xs
  map := fun f xs => xs.map f

def Goal : Prop :=
  ∀ {α β : Type} (f : α → β), Function.Injective f → ∀ (a : α) (xs : Array α),
    f a ∈ xs.map f ↔ a ∈ xs

#check @List.mem_map_of_injective
#print axioms transport

end TransportSeqInput
