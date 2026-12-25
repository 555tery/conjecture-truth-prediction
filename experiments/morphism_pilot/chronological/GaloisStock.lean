import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Lean


def Goal : Prop :=
  ∀ (G G' A B C : Type*) [Group G] [Group G'] [CommRing A] [CommRing B]
    [CommRing C] [IsDomain C] [Algebra A B] [Algebra A C] [Algebra B C]
    [FaithfulSMul B C] [IsScalarTower A B C] [Finite G] [Finite G']
    [MulSemiringAction G C] [IsGaloisGroup G A C] [MulSemiringAction G' B]
    [IsGaloisGroup G' A B] (f : G →* G')
    (hf : ∀ g x, algebraMap B C (f g • x) = g • algebraMap B C x),
    IsGaloisGroup.restrictHom G G' A B C = f

set_option maxRecDepth 2000
set_option maxHeartbeats 500000
set_option Elab.async false

run_cmd do
  if (← Lean.getEnv).contains `IsGaloisGroup.restrictHom_eq_of_algebraMap_smul then
    throwError "future target exists in historical snapshot"

theorem stockCertificate : Goal := by
  unfold Goal
  intros
  exact?

#print axioms stockCertificate
