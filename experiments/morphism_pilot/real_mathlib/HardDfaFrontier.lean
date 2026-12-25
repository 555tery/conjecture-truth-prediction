import Mathlib

namespace HardDfaFrontier

def sourceStep (s : Fin 6) (a : Fin 3) : Fin 6 :=
  if s.val = 0 then (if a.val = 2 then 1 else 0)
  else if s.val = 1 then 1
  else if s.val = 2 then (if a.val = 2 then 2 else 3)
  else if s.val = 3 then (if a.val = 0 then 4 else 2)
  else if s.val = 4 then (if a.val = 2 then 4 else 5)
  else if a.val = 0 then 2 else 4

def targetStep (s : Fin 6) (a : Fin 2) : Fin 6 :=
  if s.val = 0 then (if a.val = 0 then 0 else 1)
  else if s.val = 1 then 1
  else if s.val = 2 then (if a.val = 0 then 5 else 3)
  else if s.val = 3 then (if a.val = 0 then 2 else 3)
  else if s.val = 4 then (if a.val = 0 then 3 else 5)
  else if a.val = 0 then 4 else 5

def acceptState (s : Fin 6) : Bool := s.val == 1

def source : DFA (Fin 3) (Fin 6) where
  step := sourceStep
  start := 0
  accept := {x | acceptState x = true}

def target : DFA (Fin 2) (Fin 6) where
  step := targetStep
  start := 0
  accept := {x | acceptState x = true}

def alphabetMap (a : Fin 2) : Fin 3 :=
  if a.val = 0 then 0 else 2

def stateMap (s : Fin 6) : Fin 6 :=
  if s.val = 0 then 0
  else if s.val = 1 then 1
  else if s.val = 2 then 3
  else if s.val = 3 then 2
  else if s.val = 4 then 5
  else 4

def stateIso : Fin 6 ≃ Fin 6 where
  toFun := stateMap
  invFun := stateMap
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def shifted : DFA (Fin 2) (Fin 6) :=
  DFA.reindex stateIso (source.comap alphabetMap)

private theorem fields {α σ : Type} {M N : DFA α σ}
    (hs : M.step = N.step) (ht : M.start = N.start) (ha : M.accept = N.accept) : M = N := by
  cases M
  cases N
  simp_all

theorem witness : target = shifted := by
  apply fields
  · funext s a
    fin_cases s <;> fin_cases a <;> rfl
  · rfl
  · ext s
    change acceptState s = true ↔ acceptState (stateMap s) = true
    fin_cases s <;> decide

theorem certificate : target.accepts = List.map alphabetMap ⁻¹' source.accepts := by
  rw [witness]
  change (DFA.reindex stateIso (source.comap alphabetMap)).accepts = _
  rw [DFA.accepts_reindex, DFA.accepts_comap]

theorem sourceTwice (x : Fin 6) :
    source.step (source.step x 1) 1 = x := by
  fin_cases x <;> rfl

theorem positive_extension :
    ∃ (a : Fin 2 → Fin 3) (g : Fin 6 ≃ Fin 6),
      a 0 = 0 ∧ a 1 = 2 ∧ g 0 = 0 ∧ g 1 = 1 ∧
        target = DFA.reindex g (source.comap a) := by
  exact ⟨alphabetMap, stateIso, rfl, rfl, rfl, rfl, witness⟩

-- Contravariant letter mapping to the double transposition cannot yield the
-- target cycle: conjugacy preserves the two-step identity.
theorem refutes_bad_letter :
    ¬ (∃ (a : Fin 2 → Fin 3) (g : Fin 6 ≃ Fin 6),
      a 0 = 1 ∧ target = DFA.reindex g (source.comap a)) := by
  rintro ⟨a, g, ha, h⟩
  have ht (x : Fin 6) :
      target.step (g x) 0 = g (source.step x 1) := by
    have hs := congrArg (fun M : DFA (Fin 2) (Fin 6) => M.step (g x) 0) h
    change target.step (g x) 0 = g (source.step (g.symm (g x)) (a 0)) at hs
    rw [g.symm_apply_apply, ha] at hs
    exact hs
  have targetTwice (y : Fin 6) : target.step (target.step y 0) 0 = y := by
    obtain ⟨x, rfl⟩ := g.surjective y
    rw [ht x, ht (source.step x 1), sourceTwice]
  have bad := targetTwice 2
  change (4 : Fin 6) = 2 at bad
  exact (by decide : (4 : Fin 6) ≠ 2) bad

end HardDfaFrontier

#print axioms HardDfaFrontier.witness
#print axioms HardDfaFrontier.certificate
#print axioms HardDfaFrontier.sourceTwice
#print axioms HardDfaFrontier.positive_extension
#print axioms HardDfaFrontier.refutes_bad_letter
