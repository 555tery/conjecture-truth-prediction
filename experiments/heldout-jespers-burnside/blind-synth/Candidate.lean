import Mathlib

namespace BlindSynth
variable {G : Type*} [Group G]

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
  apply Prod.ext <;> simp only [F] <;> group

theorem unit (x : G × G) : F x (sec 1) = x := by
  rcases x with ⟨a,b⟩
  simp [F, sec]

theorem label (x y : G × G) : F x y = F x (sec y.2) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [F, sec]

theorem sec_label (g : G) : (sec g).2 = g := rfl

theorem action (x : G × G) (g h : G) :
    F (F x (sec g)) (sec h) = F x (sec (g*h)) := by
  rcases x with ⟨a,b⟩
  apply Prod.ext <;> simp only [F, sec] <;> group

theorem witness_observation (g : G) : (F (1,1) (sec g)).1 = g := by
  simp [F, sec]

def r (x y : G × G) : (G × G) × (G × G) := (y,F x y)
theorem inverse_action (x : G × G) (g : G) :
    F (F x (sec g)) (sec g⁻¹) = x := by
  rw [action, mul_inv_cancel, unit]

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
end BlindSynth
