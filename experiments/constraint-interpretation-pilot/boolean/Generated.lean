namespace Calibration

set_option linter.unusedSimpArgs false

class BooleanRingCore (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_self : ∀ a, add a a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  mul_self : ∀ a, mul a a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {R : Type} [BooleanRingCore R]

local infixl:65 " ⊞ " => BooleanRingCore.add
local infixl:70 " ⊠ " => BooleanRingCore.mul
local notation "𝟘" => (BooleanRingCore.zero : R)
local notation "𝟙" => (BooleanRingCore.one : R)

theorem left_add_zero (a : R) : 𝟘 ⊞ a = a :=
  (BooleanRingCore.add_comm 𝟘 a).trans (BooleanRingCore.add_zero a)
theorem left_mul_zero (a : R) : 𝟘 ⊠ a = 𝟘 :=
  (BooleanRingCore.mul_comm 𝟘 a).trans (BooleanRingCore.mul_zero a)
theorem left_mul_one (a : R) : 𝟙 ⊠ a = a :=
  (BooleanRingCore.mul_comm 𝟙 a).trans (BooleanRingCore.mul_one a)
theorem add_mul (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [BooleanRingCore.mul_comm (a ⊞ b) c, BooleanRingCore.mul_add,
    BooleanRingCore.mul_comm c a, BooleanRingCore.mul_comm c b]
theorem add_left_comm (a b c : R) : a ⊞ (b ⊞ c) = b ⊞ (a ⊞ c) := by
  rw [← BooleanRingCore.add_assoc, BooleanRingCore.add_comm a b, BooleanRingCore.add_assoc]
theorem mul_left_comm (a b c : R) : a ⊠ (b ⊠ c) = b ⊠ (a ⊠ c) := by
  rw [← BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm a b, BooleanRingCore.mul_assoc]
theorem add_cancel (a b : R) : a ⊞ (a ⊞ b) = b := by
  rw [← BooleanRingCore.add_assoc, BooleanRingCore.add_self, left_add_zero]
theorem mul_repeat (a b : R) : a ⊠ (a ⊠ b) = a ⊠ b := by
  rw [← BooleanRingCore.mul_assoc, BooleanRingCore.mul_self]

def o0 (x y : R) : R := (x) ⊞ (y) ⊞ (x ⊠ y)
def o1 (x y : R) : R := (x ⊠ y)
def o2 (x : R) : R := 𝟙 ⊞ (x)
theorem join_comm (x y : R) : (o0 x y) = (o0 y x) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_assoc (x y z : R) : (o0 (o0 x y) z) = (o0 x (o0 y z)) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_idem (x : R) : (o0 x x) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_comm (x y : R) : (o1 x y) = (o1 y x) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_assoc (x y z : R) : (o1 (o1 x y) z) = (o1 x (o1 y z)) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_idem (x : R) : (o1 x x) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_absorb (x y : R) : (o0 x (o1 x y)) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_absorb (x y : R) : (o1 x (o0 x y)) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_distrib (x y z : R) : (o0 x (o1 y z)) = (o1 (o0 x y) (o0 x z)) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_distrib (x y z : R) : (o1 x (o0 y z)) = (o0 (o1 x y) (o1 x z)) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_zero (x : R) : (o0 x 𝟘) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_one (x : R) : (o0 x 𝟙) = 𝟙 := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_zero (x : R) : (o1 x 𝟘) = 𝟘 := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_one (x : R) : (o1 x 𝟙) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem join_compl (x : R) : (o0 x (o2 x)) = 𝟙 := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem meet_compl (x : R) : (o1 x (o2 x)) = 𝟘 := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem held_compl_involutive (x : R) : (o2 (o2 x)) = x := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem held_de_morgan_join (x y : R) : (o2 (o0 x y)) = (o1 (o2 x) (o2 y)) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

theorem held_de_morgan_meet (x y : R) : (o2 (o1 x y)) = (o0 (o2 x) (o2 y)) := by
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]

structure AlgebraCore (R : Type) where
  zero : R
  one : R
  o0 : R → R → R
  o1 : R → R → R
  o2 : R → R
  join_comm : ∀ x y : R, (o0 x y) = (o0 y x)
  join_assoc : ∀ x y z : R, (o0 (o0 x y) z) = (o0 x (o0 y z))
  join_idem : ∀ x : R, (o0 x x) = x
  meet_comm : ∀ x y : R, (o1 x y) = (o1 y x)
  meet_assoc : ∀ x y z : R, (o1 (o1 x y) z) = (o1 x (o1 y z))
  meet_idem : ∀ x : R, (o1 x x) = x
  join_absorb : ∀ x y : R, (o0 x (o1 x y)) = x
  meet_absorb : ∀ x y : R, (o1 x (o0 x y)) = x
  join_distrib : ∀ x y z : R, (o0 x (o1 y z)) = (o1 (o0 x y) (o0 x z))
  meet_distrib : ∀ x y z : R, (o1 x (o0 y z)) = (o0 (o1 x y) (o1 x z))
  join_zero : ∀ x : R, (o0 x zero) = x
  join_one : ∀ x : R, (o0 x one) = one
  meet_zero : ∀ x : R, (o1 x zero) = zero
  meet_one : ∀ x : R, (o1 x one) = x
  join_compl : ∀ x : R, (o0 x (o2 x)) = one
  meet_compl : ∀ x : R, (o1 x (o2 x)) = zero

def model : AlgebraCore R where
  zero := 𝟘
  one := 𝟙
  o0 := o0
  o1 := o1
  o2 := o2
  join_comm := join_comm
  join_assoc := join_assoc
  join_idem := join_idem
  meet_comm := meet_comm
  meet_assoc := meet_assoc
  meet_idem := meet_idem
  join_absorb := join_absorb
  meet_absorb := meet_absorb
  join_distrib := join_distrib
  meet_distrib := meet_distrib
  join_zero := join_zero
  join_one := join_one
  meet_zero := meet_zero
  meet_one := meet_one
  join_compl := join_compl
  meet_compl := meet_compl

theorem nontrivial_preserved (h : 𝟘 ≠ 𝟙) : (model : AlgebraCore R).zero ≠ (model : AlgebraCore R).one := h

instance boolRing : BooleanRingCore Bool where
  zero := false
  one := true
  add := Bool.xor
  mul := Bool.and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  add_comm := by intro a b; cases a <;> cases b <;> decide
  add_zero := by intro a; cases a <;> decide
  add_self := by intro a; cases a <;> decide
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  mul_comm := by intro a b; cases a <;> cases b <;> decide
  mul_one := by intro a; cases a <;> decide
  mul_zero := by intro a; cases a <;> decide
  mul_self := by intro a; cases a <;> decide
  mul_add := by intro a b c; cases a <;> cases b <;> cases c <;> decide
theorem bool_model_nontrivial : (model : AlgebraCore Bool).zero ≠ (model : AlgebraCore Bool).one := nontrivial_preserved (by decide)

#print axioms model
#print axioms bool_model_nontrivial
#print axioms held_compl_involutive
#print axioms held_de_morgan_join
#print axioms held_de_morgan_meet

end Calibration
