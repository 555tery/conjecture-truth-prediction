import Mathlib

namespace SetFamilySource

abbrev Job := Fin 6
abbrev Slot := Fin 8

def choices (j : Job) : Finset Slot :=
  match j.val with
  | 0 => {0, 2, 4, 5}
  | 1 => {1, 2, 6}
  | 2 => {0, 3, 7}
  | 3 => {1, 3, 4, 5, 7}
  | 4 => {2, 4, 6, 7}
  | _ => {0, 1, 6}

#check Finset.all_card_le_biUnion_card_iff_exists_injective

end SetFamilySource
