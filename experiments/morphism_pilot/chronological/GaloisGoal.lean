import Mathlib.FieldTheory.Galois.IsGaloisGroup


def Goal : Prop :=
  ∀ (G G' A B C : Type*) [Group G] [Group G'] [CommRing A] [CommRing B]
    [CommRing C] [IsDomain C] [Algebra A B] [Algebra A C] [Algebra B C]
    [FaithfulSMul B C] [IsScalarTower A B C] [Finite G] [Finite G']
    [MulSemiringAction G C] [IsGaloisGroup G A C] [MulSemiringAction G' B]
    [IsGaloisGroup G' A B] (f : G →* G')
    (hf : ∀ g x, algebraMap B C (f g • x) = g • algebraMap B C x),
    IsGaloisGroup.restrictHom G G' A B C = f
