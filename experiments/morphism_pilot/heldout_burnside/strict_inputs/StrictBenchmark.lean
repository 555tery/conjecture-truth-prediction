import BurnsideInput
import JespersInput

universe u

namespace StrictBenchmark

def Goal : Prop :=
  ∀ (G Q : Type u) [Group G] [Group Q],
    BurnsideInput.Source.{u,u,u} G Q →
      JespersInput.ArbitraryEquationalSubvarietyCounterexample.{u}

#check Goal

end StrictBenchmark
