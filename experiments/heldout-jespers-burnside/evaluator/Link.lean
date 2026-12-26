import Transfer
import Candidate

namespace Heldout
universe u

variable {G : Type u} [Group G]

def candidateOps (G : Type u) [Group G] : YBEOps (G × G) where
  lam := fun _ y => y
  rho := BlindSynth.F
  lamInv := fun _ y => y
  rhoInv := fun x y => BlindSynth.F x (BlindSynth.sec y.2⁻¹)
  invLeft := fun x y => BlindSynth.F y (BlindSynth.sec x.2⁻¹)
  invRight := fun x _ => x

theorem candidate_rhoInv_rho (x y : G × G) :
    (candidateOps G).rhoInv ((candidateOps G).rho x y) y = x := by
  change BlindSynth.F (BlindSynth.F x y) (BlindSynth.sec y.2⁻¹) = x
  rw [BlindSynth.label x y, BlindSynth.inverse_action]

theorem candidate_rho_rhoInv (x y : G × G) :
    (candidateOps G).rho ((candidateOps G).rhoInv x y) y = x := by
  change BlindSynth.F (BlindSynth.F x (BlindSynth.sec y.2⁻¹)) y = x
  rw [BlindSynth.label (BlindSynth.F x (BlindSynth.sec y.2⁻¹)) y,
    BlindSynth.action, inv_mul_cancel, BlindSynth.unit]

def candidateLawful (G : Type u) [Group G] : IsYBE (candidateOps G) where
  braid1 := by intros; rfl
  braid2 := by intros; rfl
  braid3 := fun x y z => (BlindSynth.rack x y z).symm
  lamInv_lam := by intros; rfl
  lam_lamInv := by intros; rfl
  rhoInv_rho := candidate_rhoInv_rho
  rho_rhoInv := candidate_rho_rhoInv
  invLeft_forward := candidate_rhoInv_rho
  invRight_forward := by intros; rfl
  lam_inverse := by intros; rfl
  rho_inverse := fun x y => candidate_rho_rhoInv y x

def candidateAction (G : Type u) [Group G] : G →* Equiv.Perm (G × G) where
  toFun g := fiberPerm (candidateOps G) (candidateLawful G) (BlindSynth.sec g)
  map_one' := by
    apply Equiv.ext
    intro x
    change BlindSynth.F x (BlindSynth.sec (1 : G)⁻¹) = x
    rw [inv_one, BlindSynth.unit]
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro x
    change BlindSynth.F x (BlindSynth.sec (g*h)⁻¹) =
      BlindSynth.F (BlindSynth.F x (BlindSynth.sec h⁻¹)) (BlindSynth.sec g⁻¹)
    rw [BlindSynth.action, mul_inv_rev]

def candidateRepresentation (G : Type u) [Group G] : Representation G where
  A := G × G
  ops := candidateOps G
  lawful := candidateLawful G
  label := Prod.snd
  anchor := BlindSynth.sec
  anchor_label := BlindSynth.sec_label
  action := candidateAction G
  fiber_action := by
    intro a
    apply Equiv.ext
    intro x
    rfl
  faithful := by
    intro g h heq
    have hh := congrArg (fun p : Equiv.Perm (G × G) => (p (1,1)).1) heq
    change (BlindSynth.F (1,1) (BlindSynth.sec g⁻¹)).1 =
      (BlindSynth.F (1,1) (BlindSynth.sec h⁻¹)).1 at hh
    rw [BlindSynth.witness_observation, BlindSynth.witness_observation] at hh
    simpa using congrArg (fun x : G => x⁻¹) hh

theorem completeConditional (dummy : Type u) (h : BurnsideSeparation dummy) : Target dummy :=
  conditional_transfer dummy candidateRepresentation h

#print axioms completeConditional

end Heldout
