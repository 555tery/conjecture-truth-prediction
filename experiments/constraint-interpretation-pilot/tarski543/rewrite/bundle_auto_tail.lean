structure RecoveredCommutativeGroup {A : Type u} (op : A → A → A) where
  zero : A
  neg : A → A
  add : A → A → A
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  left_id : ∀ x, add zero x = x
  right_id : ∀ x, add x zero = x
  left_inv : ∀ x, add (neg x) x = zero
  right_inv : ∀ x, add x (neg x) = zero
  recovery : ∀ x y, add x (neg y) = op x y

def recoveredCandidate001 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = op y (op z (op x (op y z)))) (a : A) :
    RecoveredCommutativeGroup op where
  zero := op a a
  neg := fun x => op (op a a) x
  add := fun x y => op a (op (op a x) y)
  assoc := candidate_0_addition_associative op h a
  comm := candidate_0_addition_commutative op h a
  left_id := candidate_0_left_identity op h a
  right_id := candidate_0_right_identity op h a
  left_inv := candidate_0_left_inverse op h a
  right_inv := candidate_0_right_inverse op h a
  recovery := candidate_0_recover_source op h a

theorem tarski_exists_recovered_commutative_group {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = op y (op z (op x (op y z)))) (a : A) :
    Nonempty (RecoveredCommutativeGroup op) :=
  ⟨recoveredCandidate001 op h a⟩

theorem candidate001_anchor_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = op y (op z (op x (op y z)))) (a b : A) :
    (op a a = op b b) ∧
    (∀ x, op (op a a) x = op (op b b) x) ∧
    (∀ x y, op a (op (op a x) y) = op b (op (op b x) y)) := by
  exact ⟨candidate_0_zero_independent op h a b,
    fun x => candidate_0_neg_independent op h a x b,
    fun x y => candidate_0_add_independent op h a x y b⟩

#print axioms tarski_exists_recovered_commutative_group
#print axioms candidate001_anchor_independent
