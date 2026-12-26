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

namespace RecoveredCommutativeGroup

theorem zero_eq_source_square {A : Type u} {op : A → A → A}
    (G : RecoveredCommutativeGroup op) (x : A) : G.zero = op x x :=
  (G.right_inv x).symm.trans (G.recovery x x)

theorem neg_eq_source {A : Type u} {op : A → A → A}
    (G : RecoveredCommutativeGroup op) (x : A) : G.neg x = op G.zero x :=
  (G.left_id (G.neg x)).symm.trans (G.recovery G.zero x)

theorem neg_neg {A : Type u} {op : A → A → A}
    (G : RecoveredCommutativeGroup op) (x : A) : G.neg (G.neg x) = x := by
  calc
    G.neg (G.neg x) = G.add G.zero (G.neg (G.neg x)) := (G.left_id _).symm
    _ = G.add (G.add x (G.neg x)) (G.neg (G.neg x)) :=
      congrArg (fun w => G.add w (G.neg (G.neg x))) (G.right_inv x).symm
    _ = G.add x (G.add (G.neg x) (G.neg (G.neg x))) := G.assoc _ _ _
    _ = G.add x G.zero := congrArg (G.add x) (G.right_inv (G.neg x))
    _ = x := G.right_id x

theorem add_eq_source {A : Type u} {op : A → A → A}
    (G : RecoveredCommutativeGroup op) (x y : A) : G.add x y = op x (G.neg y) :=
  (congrArg (G.add x) (G.neg_neg y).symm).trans (G.recovery x (G.neg y))

theorem same_zero {A : Type u} {op : A → A → A}
    (G H : RecoveredCommutativeGroup op) : G.zero = H.zero :=
  (G.zero_eq_source_square G.zero).trans (H.zero_eq_source_square G.zero).symm

theorem same_neg {A : Type u} {op : A → A → A}
    (G H : RecoveredCommutativeGroup op) (x : A) : G.neg x = H.neg x :=
  (G.neg_eq_source x).trans
    ((congrArg (fun z => op z x) (G.same_zero H)).trans (H.neg_eq_source x).symm)

theorem same_add {A : Type u} {op : A → A → A}
    (G H : RecoveredCommutativeGroup op) (x y : A) : G.add x y = H.add x y :=
  (G.add_eq_source x y).trans
    ((congrArg (op x) (G.same_neg H y)).trans (H.add_eq_source x y).symm)

end RecoveredCommutativeGroup

theorem candidate001_anchor_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = op y (op z (op x (op y z)))) (a b : A) :
    (op a a = op b b) ∧
    (∀ x, op (op a a) x = op (op b b) x) ∧
    (∀ x y, op a (op (op a x) y) = op b (op (op b x) y)) := by
  let G := recoveredCandidate001 op h a
  let H := recoveredCandidate001 op h b
  exact ⟨G.same_zero H, G.same_neg H, G.same_add H⟩

#print axioms tarski_exists_recovered_commutative_group
#print axioms candidate001_anchor_independent
