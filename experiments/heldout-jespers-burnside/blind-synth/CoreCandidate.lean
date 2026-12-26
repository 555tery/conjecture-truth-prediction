import Lean

namespace BlindSynthCore

class Laws (G : Type u) extends Mul G, Inv G, One G where
  associativity : ∀ a b c : G, (a * b) * c = a * (b * c)
  unit_left : ∀ a : G, 1 * a = a
  unit_right : ∀ a : G, a * 1 = a
  inverse_left : ∀ a : G, a⁻¹ * a = 1
  inverse_right : ∀ a : G, a * a⁻¹ = 1

open Laws
variable {G : Type u} [Laws G]

theorem left_cancel_assoc (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← associativity, inverse_left, unit_left]

theorem right_cancel_assoc (a b : G) : a * (a⁻¹ * b) = b := by
  rw [← associativity, inverse_right, unit_left]

theorem inv_unique (a b : G) (h : a*b=1) : a⁻¹=b := by
  calc
    a⁻¹ = a⁻¹*1 := (unit_right _).symm
    _ = a⁻¹*(a*b) := congrArg (fun p => a⁻¹*p) h.symm
    _ = b := left_cancel_assoc _ _

theorem inverse_inverse (a : G) : (a⁻¹)⁻¹=a :=
  inv_unique _ _ (inverse_left _)

theorem inverse_product (a b : G) : (a*b)⁻¹ = b⁻¹*a⁻¹ := by
  apply inv_unique
  rw [associativity, right_cancel_assoc, inverse_right]

theorem inverse_unit : (1 : G)⁻¹=1 :=
  inv_unique _ _ (unit_left _)


def F (x y : G × G) : G × G :=
  let (a,b) := x
  let (c,d) := y
  ((a * d), (d⁻¹ * b * d))

def sec (g : G) : G × G := (1, g)

theorem rack (x y z : G × G) :
    F (F x y) z = F (F x z) (F y z) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨e,f⟩
  apply Prod.ext <;> simp [F, associativity, inverse_product, inverse_inverse, left_cancel_assoc, right_cancel_assoc, unit_left, unit_right]

theorem unit (x : G × G) : F x (sec 1) = x := by
  rcases x with ⟨a,b⟩
  simp [F, sec, inverse_unit, unit_left, unit_right]

theorem label (x y : G × G) : F x y = F x (sec y.2) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [F, sec, inverse_unit, unit_left, unit_right]

theorem sec_label (g : G) : (sec g).2 = g := rfl

theorem action (x : G × G) (g h : G) :
    F (F x (sec g)) (sec h) = F x (sec (g*h)) := by
  rcases x with ⟨a,b⟩
  apply Prod.ext <;> simp [F, sec, associativity, inverse_product, inverse_inverse, left_cancel_assoc, right_cancel_assoc, unit_left, unit_right]

theorem witness_observation (g : G) : (F (1,1) (sec g)).1 = g := by
  simp [F, sec, inverse_unit, unit_left, unit_right]

def r (x y : G × G) : (G × G) × (G × G) := (y,F x y)
theorem inverse_action (x : G × G) (g : G) :
    F (F x (sec g)) (sec g⁻¹) = x := by
  rw [action, inverse_right, unit]

theorem ybe (x y z : G × G) :
    let a := r x y
    let b := r a.2 z
    let c := r a.1 b.1
    let d := r y z
    let e := r x d.1
    let f := r e.2 d.2
    (c.1,c.2,b.2) = (e.1,f.1,f.2) := by
  simp only [r]
  rw [rack]


#print axioms rack
#print axioms action
#print axioms witness_observation
#print axioms ybe

theorem inverse_right_translation (x y : G × G) :
    F (F x (sec y.2⁻¹)) y = x ∧ F (F x y) (sec y.2⁻¹) = x := by
  constructor
  · rw [label (F x (sec y.2⁻¹)) y, action, inverse_left, unit]
  · rw [label x y, action, inverse_right, unit]

def invR (p : (G × G) × (G × G)) : (G × G) × (G × G) :=
  (F p.2 (sec p.1.2⁻¹), p.1)

theorem global_inverse (x y : G × G) :
    invR (r x y) = (x,y) ∧ r (invR (x,y)).1 (invR (x,y)).2 = (x,y) := by
  constructor
  · exact Prod.ext (inverse_right_translation x y).2 rfl
  · exact Prod.ext rfl (inverse_right_translation y x).1

#print axioms inverse_right_translation
#print axioms global_inverse

end BlindSynthCore
