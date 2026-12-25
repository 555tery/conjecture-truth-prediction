import Mathlib.Combinatorics.Quiver.Schreier
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.MulAction
import Mathlib.Algebra.Group.Action.Pretransitive

namespace Quiver.SchreierGraph
variable {V M S : Type*} [Monoid M] [MulAction M V] (ι : S → M)

theorem pilotDirectedReachableIff (x y : SchreierGraph V ι) :
    Reachable x y ↔ ∃ g ∈ Submonoid.closure (Set.range ι), g • x = y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨1, Submonoid.one_mem _, one_smul M x⟩
    | cons p e ih =>
      obtain ⟨g, hg, hgx⟩ := ih
      obtain ⟨s, hs⟩ := e
      refine ⟨ι s * g, Submonoid.mul_mem _ (Submonoid.subset_closure (Set.mem_range_self s)) hg, ?_⟩
      rw [mul_smul, hgx, hs]
  · rintro ⟨g, hg, rfl⟩
    have hgen (m : M) (hm : m ∈ Submonoid.closure (Set.range ι)) :
        ∀ z : SchreierGraph V ι, Reachable z (m • z) := by
      refine Submonoid.closure_induction
        (motive := fun a _ => ∀ z : SchreierGraph V ι, Reachable z (a • z)) ?_ ?_ ?_ hm
      · rintro _ ⟨s, rfl⟩ z
        have e : z ⟶ (ι s • z) := ⟨s, rfl⟩
        exact e.reachable
      · intro z
        simpa only [one_smul] using (Reachable.refl z)
      · intro a b ha hb ia ib z
        simpa only [mul_smul] using (ib z).trans (ia (b • z))
    exact hgen g hg x

theorem pilotAllReachableIffPretransitive :
    (∀ x y : SchreierGraph V ι, Reachable x y) ↔
      MulAction.IsPretransitive (Submonoid.closure (Set.range ι)) (SchreierGraph V ι) := by
  constructor
  · intro h
    constructor
    intro x y
    obtain ⟨g, hg, hxy⟩ := (pilotDirectedReachableIff ι x y).mp (h x y)
    exact ⟨⟨g, hg⟩, hxy⟩
  · intro h x y
    obtain ⟨g, hg⟩ := h.exists_smul_eq x y
    exact (pilotDirectedReachableIff ι x y).mpr ⟨g.val, g.property, hg⟩

#print axioms pilotDirectedReachableIff
#print axioms pilotAllReachableIffPretransitive
end Quiver.SchreierGraph
