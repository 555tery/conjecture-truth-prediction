import Mathlib.FieldTheory.Galois.IsGaloisGroup
import PersistentChronologicalDeepTrace


def Goal : Prop :=
  ∀ (G G' A B C : Type*) [Group G] [Group G'] [CommRing A] [CommRing B]
    [CommRing C] [IsDomain C] [Algebra A B] [Algebra A C] [Algebra B C]
    [FaithfulSMul B C] [IsScalarTower A B C] [Finite G] [Finite G']
    [MulSemiringAction G C] [IsGaloisGroup G A C] [MulSemiringAction G' B]
    [IsGaloisGroup G' A B] (f : G →* G')
    (hf : ∀ g x, algebraMap B C (f g • x) = g • algebraMap B C x),
    IsGaloisGroup.restrictHom G G' A B C = f

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 2000

#persistent_deep_definition "val" "galois-restriction" "galois-restrict-unique" IsGaloisGroup.restrictHom_eq_of_algebraMap_smul Goal limit 24 cap 100000 repeats 5 seed 6841

