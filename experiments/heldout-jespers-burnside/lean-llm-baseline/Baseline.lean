import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Group

universe u v

namespace BlindBaseline

abbrev Word (I : Type*) := List (I × Bool)

def eval {I G : Type*} [Group G] (f : I → G) : Word I → G
  | [] => 1
  | p :: l => (if p.2 then f p.1 else (f p.1)⁻¹) * eval f l

theorem eval_append {I G : Type*} [Group G] (f : I → G) (l k : Word I) :
    eval f (l ++ k) = eval f l * eval f k := by
  induction l with
  | nil => simp [eval]
  | cons p l ih => simp [eval, ih, mul_assoc]

def flipWord {I : Type*} (l : Word I) : Word I :=
  l.reverse.map (fun p => (p.1, !p.2))

theorem eval_flip {I G : Type*} [Group G] (f : I → G) (l : Word I) :
    eval f (flipWord l) = (eval f l)⁻¹ := by
  induction l with
  | nil => simp [flipWord, eval]
  | cons p l ih =>
    rw [show flipWord (p :: l) = flipWord l ++ [(p.1, !p.2)] by simp [flipWord]]
    rw [eval_append, ih]
    rcases p with ⟨i, b⟩
    cases b <;> simp [eval, mul_inv_rev]

theorem eval_map {I G H : Type*} [Group G] [Group H]
    (φ : G →* H) (f : I → G) (l : Word I) :
    eval (fun i => φ (f i)) l = φ (eval f l) := by
  induction l with
  | nil => simp [eval]
  | cons p l ih =>
    rcases p with ⟨i, b⟩
    cases b <;> simp [eval, ih]

structure RackSolution (X : Type*) where
  trans : X → Equiv.Perm X
  selfdist : ∀ x y z, trans z (trans y x) = trans (trans z y) (trans z x)

def left {X : Type*} (_P : RackSolution X) (_x y : X) := y
def right {X : Type*} (P : RackSolution X) (x y : X) := P.trans y x
def leftInv {X : Type*} (_P : RackSolution X) (_x y : X) := y
def rightInv {X : Type*} (P : RackSolution X) (x y : X) := (P.trans y).symm x

theorem component_inverse {X : Type*} (P : RackSolution X) (x y : X) :
    leftInv P x (left P x y) = y ∧ left P x (leftInv P x y) = y ∧
    rightInv P (right P x y) y = x ∧ right P (rightInv P x y) y = x := by
  simp [left, right, leftInv, rightInv]

def r {X : Type*} (P : RackSolution X) : Equiv.Perm (X × X) where
  toFun := fun p => (left P p.1 p.2, right P p.1 p.2)
  invFun := fun p => (rightInv P p.2 p.1, p.1)
  left_inv := by intro p; rcases p with ⟨x,y⟩; simp [left, right, rightInv]
  right_inv := by intro p; rcases p with ⟨x,y⟩; simp [left, right, rightInv]

def r12 {X : Type*} (P : RackSolution X) (p : X × X × X) : X × X × X :=
  ((r P (p.1,p.2.1)).1, (r P (p.1,p.2.1)).2, p.2.2)

def r23 {X : Type*} (P : RackSolution X) (p : X × X × X) : X × X × X :=
  (p.1, (r P (p.2.1,p.2.2)).1, (r P (p.2.1,p.2.2)).2)

theorem braid {X : Type*} (P : RackSolution X) (p : X × X × X) :
    r12 P (r23 P (r12 P p)) = r23 P (r12 P (r23 P p)) := by
  rcases p with ⟨x,y,z⟩
  exact congrArg (fun t => (z, P.trans z y, t)) (P.selfdist x y z)

-- These are actual binary operation terms, written without permutation composition.
def run {I X : Type*} (P : RackSolution X) (f : I → X) : Word I → X → X
  | [], x => x
  | p :: l, x => if p.2 then right P (run P f l x) (f p.1)
                   else rightInv P (run P f l x) (f p.1)

theorem run_eq_eval {I X : Type*} (P : RackSolution X) (f : I → X)
    (l : Word I) (x : X) : run P f l x = eval (fun i => P.trans (f i)) l x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,b⟩
    cases b <;> simp [run, eval, ih, right, rightInv, Equiv.Perm.mul_apply]

def powerTerm {I X : Type*} (P : RackSolution X) (f : I → X) (l : Word I) :
    Nat → X → X
  | 0, x => x
  | n+1, x => run P f l (powerTerm P f l n x)

theorem powerTerm_eq_eval {I X : Type*} (P : RackSolution X) (f : I → X) (l : Word I)
    (n : Nat) (x : X) :
    powerTerm P f l n x = (eval (fun i => P.trans (f i)) l ^ n) x := by
  induction n with
  | zero => simp [powerTerm]
  | succ n ih => rw [powerTerm, ih, run_eq_eval, pow_succ', Equiv.Perm.mul_apply]

-- Every finite signed list corresponds to one equation schema, with its entries
-- independently substituted elements of X and an extra variable x.
def ClassLaw {X : Type*} (n : Nat) (P : RackSolution X) : Prop :=
  ∀ (l : Word X) (x : X), powerTerm P id l n x = x

def TargetLaw {X : Type*} (P : RackSolution X) (w : Word Nat) : Prop :=
  ∀ (f : Nat → X) (x : X), run P f w x = x

def transGroup {X : Type*} (P : RackSolution X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∃ l : Word X, eval P.trans l = g}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro a b ⟨l,rfl⟩ ⟨k,rfl⟩
    exact ⟨l ++ k, eval_append P.trans l k⟩
  inv_mem' := by
    rintro a ⟨l,rfl⟩
    exact ⟨flipWord l, eval_flip P.trans l⟩

def generator {X : Type*} (P : RackSolution X) (y : X) : transGroup P :=
  ⟨P.trans y, ⟨[(y,true)], by simp [eval]⟩⟩

theorem finiteTransfer {X : Type u} [Finite X] (n : Nat) (w : Word Nat)
    (premise : ∀ (H : Type u) [Group H] [Finite H], (∀ h : H, h^n=1) →
      ∀ f : Nat → H, eval f w = 1)
    (P : RackSolution X) (hc : ClassLaw n P) : TargetLaw P w := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  intro f x
  have hexp : ∀ h : transGroup P, h^n = 1 := by
    intro h
    apply Subtype.ext
    change (h.val : Equiv.Perm X)^n = 1
    obtain ⟨l, hl⟩ := h.property
    rw [← hl]
    ext y
    have hq := hc l y
    rw [powerTerm_eq_eval] at hq
    exact hq
  have hw := premise (transGroup P) hexp (fun i => generator P (f i))
  have hp : eval (fun i => P.trans (f i)) w = 1 := by
    calc
      _ = (transGroup P).subtype (eval (fun i => generator P (f i)) w) :=
        eval_map (transGroup P).subtype (fun i => generator P (f i)) w
      _ = 1 := by rw [hw, map_one]
  rw [run_eq_eval, hp] <;> rfl

def actionPerm {G : Type*} [Group G] (g : G) : Equiv.Perm (G ⊕ G) where
  toFun := fun x => match x with
    | Sum.inl h => Sum.inl (g*h*g⁻¹)
    | Sum.inr h => Sum.inr (g*h)
  invFun := fun x => match x with
    | Sum.inl h => Sum.inl (g⁻¹*h*g)
    | Sum.inr h => Sum.inr (g⁻¹*h)
  left_inv := by
    intro x
    cases x with
    | inl h =>
      change Sum.inl (g⁻¹ * (g*h*g⁻¹) * g) = Sum.inl h
      congr 1
      group
    | inr h =>
      change Sum.inr (g⁻¹*(g*h)) = Sum.inr h
      congr 1
      group
  right_inv := by
    intro x
    cases x with
    | inl h =>
      change Sum.inl (g * (g⁻¹*h*g) * g⁻¹) = Sum.inl h
      congr 1
      group
    | inr h =>
      change Sum.inr (g*(g⁻¹*h)) = Sum.inr h
      congr 1
      group

def actionHom (G : Type*) [Group G] : G →* Equiv.Perm (G ⊕ G) where
  toFun := actionPerm
  map_one' := by
    ext x
    cases x <;> simp [actionPerm]
  map_mul' := by
    intro a b
    ext x
    cases x <;> simp [actionPerm, Equiv.Perm.mul_apply] <;> group

def aug {G : Type*} [Group G] : G ⊕ G → G
  | Sum.inl g => g
  | Sum.inr _ => 1

theorem aug_action {G : Type*} [Group G] (g : G) (x : G ⊕ G) :
    aug (actionHom G g x) = g * aug x * g⁻¹ := by
  cases x <;> simp [aug, actionHom, actionPerm]

def witnessRack (G : Type*) [Group G] : RackSolution (G ⊕ G) where
  trans y := actionHom G (aug y)
  selfdist := by
    intro x y z
    change actionHom G (aug z) (actionHom G (aug y) x) =
      actionHom G (aug (actionHom G (aug z) y)) (actionHom G (aug z) x)
    rw [aug_action]
    have h : aug z * aug y = (aug z * aug y * (aug z)⁻¹) * aug z := by group
    calc
      _ = actionHom G (aug z * aug y) x := by rw [map_mul] <;> rfl
      _ = actionHom G ((aug z * aug y * (aug z)⁻¹) * aug z) x := by rw [← h]
      _ = _ := by rw [map_mul] <;> rfl

theorem witnessClass {G : Type*} [Group G] (n : Nat) (hexp : ∀ g : G, g^n=1) :
    ClassLaw n (witnessRack G) := by
  intro l x
  rw [powerTerm_eq_eval]
  change (eval (fun y => actionHom G (aug y)) l ^ n) x = x
  rw [eval_map, ← map_pow, hexp, map_one] <;> rfl

theorem witnessFailure {G : Type*} [Group G] (w : Word Nat) (f : Nat → G)
    (bad : eval f w ≠ 1) : ¬ TargetLaw (witnessRack G) w := by
  intro h
  have hh := h (fun i => Sum.inl (f i)) (Sum.inr 1)
  rw [run_eq_eval] at hh
  change eval (fun i => actionHom G (f i)) w (Sum.inr 1) = Sum.inr 1 at hh
  rw [eval_map] at hh
  change Sum.inr ((eval f w)*1) = Sum.inr 1 at hh
  exact bad (by simpa using hh)

-- Fixed syntax (words in countably many variable names), independently of X.
def EquationSchema {X : Type*} (n : Nat) (P : RackSolution X) : Prop :=
  ∀ (w : Word Nat) (f : Nat → X) (x : X), powerTerm P f w n x = x

theorem eval_relabel {I J H : Type*} [Group H] (g : I → H)
    (f : J → I) (w : Word J) :
    eval g (w.map (fun p => (f p.1, p.2))) = eval (fun i => g (f i)) w := by
  induction w with
  | nil => rfl
  | cons p w ih => simp [eval, ih]

-- Any signed tuple of actual elements is a valuation of a finite word in Nat labels.
theorem realize {X : Type*} (l : Word X) (default : X) :
    ∃ (f : Nat → X) (w : Word Nat), w.map (fun p => (f p.1, p.2)) = l := by
  induction l with
  | nil => exact ⟨fun _ => default, [], rfl⟩
  | cons p l ih =>
    obtain ⟨f, w, hw⟩ := ih
    let f' : Nat → X := fun i => match i with
      | 0 => p.1
      | j+1 => f j
    refine ⟨f', (0, p.2) :: w.map (fun q => (q.1+1, q.2)), ?_⟩
    simp [f', List.map_map, Function.comp_def, hw]

theorem class_iff_schema {X : Type*} (n : Nat) (P : RackSolution X) :
    ClassLaw n P ↔ EquationSchema n P := by
  constructor
  · intro hc w f x
    have h := hc (w.map (fun p => (f p.1, p.2))) x
    rw [powerTerm_eq_eval, eval_relabel] at h
    rw [powerTerm_eq_eval]
    exact h
  · intro hs l x
    obtain ⟨f, w, hw⟩ := realize l x
    have h := hs w f x
    rw [powerTerm_eq_eval] at h
    rw [powerTerm_eq_eval, ← hw, eval_relabel]
    exact h

theorem conditionalTransfer (n : Nat) (_hn : 0 < n) (w : Word Nat)
    (premise : ∀ (H : Type u) [Group H] [Finite H], (∀ h : H, h^n=1) →
      ∀ f : Nat → H, eval f w = 1)
    (G : Type u) [Group G] (hexp : ∀ g : G, g^n=1)
    (f : Nat → G) (bad : eval f w ≠ 1) :
    (∀ (X : Type u) [Finite X] (P : RackSolution X), EquationSchema n P → TargetLaw P w)
    ∧ (∃ (X : Type u) (P : RackSolution X),
      Nonempty X ∧ EquationSchema n P ∧ ¬ TargetLaw P w) := by
  constructor
  · intro X _ P hc
    exact finiteTransfer n w premise P ((class_iff_schema n P).mpr hc)
  · exact ⟨G ⊕ G, witnessRack G, ⟨Sum.inr 1⟩, (class_iff_schema n _).mp (witnessClass n hexp), witnessFailure w f bad⟩

#print axioms BlindBaseline.conditionalTransfer
#print axioms BlindBaseline.braid

end BlindBaseline
