set_option maxHeartbeats 0

example {R : Type} [Semiring R] (p q r : Polynomial R) :
    p = q → (p = q ∨ p = r) := by
  compare_lazy_preaction "collision_poly_left"
  exact Or.inl

example {R : Type} [Semiring R] (p q r : Polynomial R) :
    p = q → (p = r ∨ p = q) := by
  compare_lazy_preaction "collision_poly_right"
  exact Or.inr

example {m n R : Type} (A B C : Matrix m n R) :
    A = B → (A = B ∨ A = C) := by
  compare_lazy_preaction "collision_matrix_left"
  exact Or.inl

example {m n R : Type} (A B C : Matrix m n R) :
    A = B → (A = C ∨ A = B) := by
  compare_lazy_preaction "collision_matrix_right"
  exact Or.inr

example {α β : Type} [Preorder α] [Preorder β] (f : α ≃o β) (x y z : α) :
    f x ≤ f y → (f x ≤ f y ∨ f x ≤ f z) := by
  compare_lazy_preaction "collision_order_left"
  exact Or.inl

example {α β : Type} [Preorder α] [Preorder β] (f : α ≃o β) (x y z : α) :
    f x ≤ f y → (f x ≤ f z ∨ f x ≤ f y) := by
  compare_lazy_preaction "collision_order_right"
  exact Or.inr
