set_option maxHeartbeats 0

example {α : Type} [DecidableEq α] (s t : Finset α) (x : α) :
    x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t := by
  compare_lazy_preaction "tie_finset_inter"
  simp

example {α : Type} [DecidableEq α] (s t : Finset α) (x : α) :
    x ∈ s ∪ t ↔ x ∈ t ∨ x ∈ s := by
  compare_lazy_preaction "tie_finset_union"
  simp [or_comm]

example {R M N : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (x : M) :
    x ∈ LinearMap.ker f ↔ f x = 0 := by
  compare_lazy_preaction "tie_linear_ker"
  simp

example {R M N : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (x : M) :
    f x = 0 ↔ x ∈ LinearMap.ker f := by
  compare_lazy_preaction "tie_linear_ker_reverse"
  simp

example {R : Type} [Semiring R] (p q : Polynomial R) :
    p = q ↔ (p = q) ∧ (q = p) := by
  compare_lazy_preaction "tie_polynomial_iff"
  constructor
  · intro h
    exact ⟨h,h.symm⟩
  · exact And.left

example {R : Type} [Semiring R] (p q r : Polynomial R) :
    (p = q ∧ q = r) ↔ (q = p ∧ r = q) := by
  compare_lazy_preaction "tie_polynomial_nested_iff"
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h.symm,k.symm⟩
  · rintro ⟨h,k⟩
    exact ⟨h.symm,k.symm⟩

example {m n R : Type} (A : Matrix m n R) :
    A.transpose.transpose = A := by
  compare_lazy_preaction "tie_matrix_transpose"
  rfl

example {m n R : Type} (A B : Matrix m n R) :
    A = B ↔ A.transpose = B.transpose := by
  compare_lazy_preaction "tie_matrix_transpose_inj"
  constructor
  · intro h
    rw [h]
  · intro h
    have h' := congrArg Matrix.transpose h
    exact h'

example {α β : Type} [Preorder α] [Preorder β] (f : α ≃o β) (x y : α) :
    f x ≤ f y ↔ x ≤ y := by
  compare_lazy_preaction "tie_orderiso_le"
  exact f.le_iff_le

example {α β : Type} [Preorder α] [Preorder β] (f : α ≃o β) (x : α) :
    f.symm (f x) = x ↔ f x = f x := by
  compare_lazy_preaction "tie_orderiso_cancel_iff"
  simp

example {α β : Type} (x : α) (y : β) :
    (x,y).1 = x ↔ (x,y).2 = y := by
  compare_lazy_preaction "tie_prod_iff"
  constructor <;> intro <;> rfl

example {α β : Type} (x x' : α) (y y' : β) :
    (x = x' ∧ y = y') ↔ (x',y') = (x,y) := by
  compare_lazy_preaction "tie_prod_eq"
  constructor
  · rintro ⟨h,k⟩
    cases h
    cases k
    rfl
  · intro h
    exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
