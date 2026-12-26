set_option autoImplicit false

universe u

def candidate_4293 {A : Type u} (op : A → A → A) (x y : A) : A := (op x (op x y))
theorem certificate_4293 {A : Type u} (op : A → A → A)
    (h : ∀ x y : A, (op x (op x y)) = (op y (op y x))) (x y : A) :
    candidate_4293 op x y = candidate_4293 op y x := by
  unfold candidate_4293
  calc
    (op x (op x y)) = (op y (op y x)) := (h x y)

#print axioms certificate_4293

def counterOp (x y : Fin 2) : Fin 2 := if x = 0 then (if y = 0 then 0 else 0) else (if y = 0 then 1 else 0)

theorem counter_source : ∀ x y : Fin 2, (counterOp x (counterOp x y)) = (counterOp y (counterOp y x)) := by decide

theorem counter_not_comm : counterOp 0 1 ≠ counterOp 1 0 := by decide

#print axioms counter_source

#print axioms counter_not_comm

def candidate_4321 {A : Type u} (op : A → A → A) (x y : A) : A := (op x (op y x))
theorem certificate_4321 {A : Type u} (op : A → A → A)
    (h : ∀ x y : A, (op x (op y x)) = (op y (op x y))) (x y : A) :
    candidate_4321 op x y = candidate_4321 op y x := by
  unfold candidate_4321
  calc
    (op x (op y x)) = (op y (op x y)) := (h x y)

#print axioms certificate_4321

def candidate_4343 {A : Type u} (op : A → A → A) (x y : A) : A := (op x (op y y))
theorem certificate_4343 {A : Type u} (op : A → A → A)
    (h : ∀ x y : A, (op x (op y y)) = (op y (op x x))) (x y : A) :
    candidate_4343 op x y = candidate_4343 op y x := by
  unfold candidate_4343
  calc
    (op x (op y y)) = (op y (op x x)) := (h x y)

#print axioms certificate_4343
