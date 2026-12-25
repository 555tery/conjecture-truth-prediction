import Mathlib

namespace MaskScheduleTarget

abbrev Job := Fin 6
abbrev Slot := Fin 8

def masks (j : Job) : Nat :=
  match j.val with
  | 0 => 244
  | 1 => 154
  | 2 => 41
  | 3 => 76
  | 4 => 135
  | _ => 35

def Eligible (j : Job) (k : Slot) : Prop :=
  (masks j).testBit k.val = true

instance (j : Job) (k : Slot) : Decidable (Eligible j k) := by
  unfold Eligible
  infer_instance

noncomputable def neighbors (A : Finset Slot) (J : Finset Job) : Finset Slot := by
  classical
  exact A.filter (fun k => ∃ j ∈ J, Eligible j k)

def Feasible (A : Finset Slot) : Prop :=
  ∃ f : Job → Slot, Function.Injective f ∧ ∀ j, f j ∈ A ∧ Eligible j (f j)

def Capacity (A : Finset Slot) : Prop :=
  ∀ J : Finset Job, J.card ≤ (neighbors A J).card

def HallStatement : Prop :=
  ∀ A : Finset Slot, Capacity A ↔ Feasible A

end MaskScheduleTarget
