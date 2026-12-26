set_option autoImplicit false

def counterOp (x y : Fin 2) : Fin 2 := if x = 0 then (if y = 0 then 0 else 0) else (if y = 0 then 1 else 0)

theorem counter_source : ∀ x y : Fin 2, (counterOp x (counterOp x y)) = (counterOp y (counterOp y x)) := by decide

theorem counter_not_comm : counterOp 0 1 ≠ counterOp 1 0 := by decide

theorem corrupt_map : counterOp 0 1 = counterOp 1 0 := by decide
