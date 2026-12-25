import StrictBenchmark
import TheoryWitnessNormalization

universe u

namespace StrictNormalizedShape

def NormalizedGoal : Prop :=
  ∀ (G Q : Type u) [Group G] [Group Q],
    BurnsideInput.Source.{u,u,u} G Q →
      ∃ (X : Type u) (M : JespersInput.Solution X), Infinite X ∧
        ¬ (TheoryWitnessNormalization.finiteClosure (@JespersInput.Satisfies.{u}) M ⊆
          TheoryWitnessNormalization.theory (@JespersInput.Satisfies.{u}) M)

theorem equivalent : StrictBenchmark.Goal.{u} ↔ NormalizedGoal.{u} := by
  constructor
  · intro h G Q _ _ src
    exact (TheoryWitnessNormalization.closure_iff (@JespersInput.Satisfies.{u})).mp (h G Q src)
  · intro h G Q _ _ src
    exact (TheoryWitnessNormalization.closure_iff (@JespersInput.Satisfies.{u})).mpr (h G Q src)

#print axioms equivalent

end StrictNormalizedShape
