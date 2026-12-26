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

universe u v

namespace BlindSynth
namespace Transfer

inductive Word (A : Type u) where
  | one : Word A
  | atom : A → Word A
  | mul : Word A → Word A → Word A
  | inv : Word A → Word A

def eval {A : Type u} {H : Type v} [Group H] (f : A → H) : Word A → H
  | .one => 1
  | .atom i => f i
  | .mul s t => eval f s * eval f t
  | .inv s => (eval f s)⁻¹

theorem eval_hom {A : Type*} {H K : Type*} [Group H] [Group K]
    (h : H →* K) (f : A → H) (t : Word A) :
    h (eval f t) = eval (fun i => h (f i)) t := by
  induction t <;> simp_all [eval]

def generated {X : Type u} (R : X → Equiv.Perm X) : Subgroup (Equiv.Perm X) where
  carrier := {p | ∃ t : Word X, eval R t = p}
  one_mem' := ⟨.one, rfl⟩
  mul_mem' := by
    rintro a b ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.mul s t, rfl⟩
  inv_mem' := by
    rintro a ⟨s, rfl⟩
    exact ⟨.inv s, rfl⟩

def lift {X : Type u} (R : X → Equiv.Perm X) (x : X) : generated R :=
  ⟨R x, ⟨.atom x, rfl⟩⟩

def ExponentEquations {X : Type u} (R : X → Equiv.Perm X) (n : ℕ) : Prop :=
  ∀ t : Word X, eval R t ^ n = 1

def FiniteGroupPremise {k : ℕ} (w : Word (Fin k)) (n : ℕ) : Prop :=
  ∀ (H : Type u) [Group H] [Finite H],
    (∀ h : H, h ^ n = 1) → ∀ a : Fin k → H, eval a w = 1

theorem finite_transfer {X : Type u} [Finite X] {k : ℕ}
    (w : Word (Fin k)) (n : ℕ)
    (burn : FiniteGroupPremise.{u} w n)
    (R : X → Equiv.Perm X) (E : ExponentEquations R n)
    (a : Fin k → X) : eval (fun i => R (a i)) w = 1 := by
  classical
  letI := Fintype.ofFinite X
  let H := generated R
  let b : Fin k → H := fun i => lift R (a i)
  have exponent : ∀ h : H, h ^ n = 1 := by
    intro h
    apply Subtype.ext
    change h.val ^ n = 1
    obtain ⟨t, ht⟩ := h.property
    simpa only [ht] using E t
  have hw := burn H exponent b
  have hh := congrArg H.subtype hw
  rw [map_one, eval_hom] at hh
  exact hh

theorem exponent_transfer {G X : Type*} [Group G] (h : G →* Equiv.Perm X)
    (label : X → G) (n : ℕ) (exponent : ∀ g : G, g ^ n = 1) :
    ExponentEquations (fun x => h (label x)) n := by
  intro t
  rw [← eval_hom, ← map_pow, exponent, map_one]

theorem failure_transfer {G X : Type*} [Group G] (h : G →* Equiv.Perm X)
    (inj : Function.Injective h) (label : X → G) (sec : G → X)
    (section_law : ∀ g, label (sec g) = g)
    {k : ℕ} (w : Word (Fin k)) (a : Fin k → G) (bad : eval a w ≠ 1) :
    ∃ b : Fin k → X, eval (fun i => h (label (b i))) w ≠ 1 := by
  refine ⟨fun i => sec (a i), ?_⟩
  simp only [section_law]
  rw [← eval_hom]
  intro hw
  apply bad
  apply inj
  simpa using hw

end Transfer

variable {G : Type u} [Group G]

def perm (g : G) : Equiv.Perm (G × G) where
  toFun x := F x (sec g⁻¹)
  invFun x := F x (sec g)
  left_inv x := by
    change F (F x (sec g⁻¹)) (sec g) = x
    rw [action, inv_mul_cancel, unit]
  right_inv x := by
    change F (F x (sec g)) (sec g⁻¹) = x
    rw [action, mul_inv_cancel, unit]

def rep : G →* Equiv.Perm (G × G) where
  toFun := perm
  map_one' := by
    apply Equiv.ext
    intro x
    change F x (sec (1 : G)⁻¹) = x
    simpa using unit x
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change F x (sec (g*h)⁻¹) = F (F x (sec h⁻¹)) (sec g⁻¹)
    rw [action, mul_inv_rev]

theorem rep_injective : Function.Injective (rep : G → Equiv.Perm (G × G)) := by
  intro g h eq
  have z := congrArg (fun p : Equiv.Perm (G × G) => (p (1,1)).1) eq
  change (F (1,1) (sec g⁻¹)).1 = (F (1,1) (sec h⁻¹)).1 at z
  rw [witness_observation, witness_observation] at z
  simpa using congrArg Inv.inv z

theorem inverse_right_translation (x y : G × G) :
    F ((rep y.2) x) y = x ∧ (rep y.2) (F x y) = x := by
  change F (F x (sec y.2⁻¹)) y = x ∧ F (F x y) (sec y.2⁻¹) = x
  constructor
  · rw [label (F x (sec y.2⁻¹)) y, action, inv_mul_cancel, unit]
  · rw [label x y, action, mul_inv_cancel, unit]

def R (y : G × G) : Equiv.Perm (G × G) := rep y.2

theorem global_bijection : Function.Bijective (fun p : (G × G) × (G × G) => r p.1 p.2) := by
  let invR := fun p : (G × G) × (G × G) => ((R p.1) p.2, p.1)
  have left : Function.LeftInverse invR (fun p : (G × G) × (G × G) => r p.1 p.2) := by
    rintro ⟨x,y⟩
    exact Prod.ext (inverse_right_translation x y).2 rfl
  have right : Function.RightInverse invR (fun p : (G × G) × (G × G) => r p.1 p.2) := by
    rintro ⟨y,z⟩
    exact Prod.ext rfl (inverse_right_translation z y).1
  exact ⟨left.injective, right.surjective⟩

theorem infinite_witness {k : ℕ} (w : Transfer.Word (Fin k)) (n : ℕ)
    (exponent : ∀ g : G, g ^ n = 1) (a : Fin k → G)
    (bad : Transfer.eval a w ≠ 1) :
    Transfer.ExponentEquations (R : G × G → Equiv.Perm (G × G)) n ∧
    ∃ b : Fin k → G × G, Transfer.eval (fun i => R (b i)) w ≠ 1 := by
  constructor
  · exact Transfer.exponent_transfer rep Prod.snd n exponent
  · exact Transfer.failure_transfer rep rep_injective Prod.snd sec sec_label w a bad

#print axioms Transfer.finite_transfer
#print axioms Transfer.exponent_transfer
#print axioms Transfer.failure_transfer
#print axioms inverse_right_translation
#print axioms global_bijection
#print axioms infinite_witness


theorem conditional_end_to_end {k : ℕ} (w : Transfer.Word (Fin k)) (n : ℕ)
    (burn : Transfer.FiniteGroupPremise.{u} w n)
    (exponent : ∀ g : G, g ^ n = 1) (a : Fin k → G)
    (bad : Transfer.eval a w ≠ 1) :
    (∀ (X : Type u) [Finite X] (S : X → Equiv.Perm X),
       Transfer.ExponentEquations S n → ∀ b : Fin k → X, ∀ x : X,
       Transfer.eval (fun i => S (b i)) w x = x) ∧
    (∀ x y z : G × G, F (F x y) z = F (F x z) (F y z)) ∧
    Function.Bijective (fun p : (G × G) × (G × G) => r p.1 p.2) ∧
    (∀ x y : G × G, F ((R y) x) y = x ∧ (R y) (F x y) = x) ∧
    Transfer.ExponentEquations (R : G × G → Equiv.Perm (G × G)) n ∧
    (∃ b : Fin k → G × G, ∃ x : G × G,
       Transfer.eval (fun i => R (b i)) w x ≠ x) := by
  refine ⟨?_, rack, global_bijection, inverse_right_translation, ?_, ?_⟩
  · intro X inst S E b x
    rw [Transfer.finite_transfer w n burn S E b]
    rfl
  · exact (infinite_witness w n exponent a bad).1
  · obtain ⟨b,hb⟩ := (infinite_witness w n exponent a bad).2
    refine ⟨b, ?_⟩
    by_contra! h
    apply hb
    apply Equiv.ext
    exact h

#print axioms conditional_end_to_end

end BlindSynth
