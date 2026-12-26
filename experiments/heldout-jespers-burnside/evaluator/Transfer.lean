import Input

namespace Heldout
universe u

abbrev SignedWord (I : Type*) := List (I × Bool)

def wordEval {I G : Type*} [Group G] (f : I → G) : SignedWord I → G
  | [] => 1
  | p :: l => (if p.2 then f p.1 else (f p.1)⁻¹) * wordEval f l

theorem wordEval_append {I G : Type*} [Group G] (f : I → G) (l k : SignedWord I) :
    wordEval f (l ++ k) = wordEval f l * wordEval f k := by
  induction l with
  | nil => simp [wordEval]
  | cons p l ih => simp [wordEval, ih, mul_assoc]

def invertWord {I : Type*} (l : SignedWord I) : SignedWord I :=
  l.reverse.map (fun p => (p.1, !p.2))

theorem wordEval_inverse {I G : Type*} [Group G] (f : I → G) (l : SignedWord I) :
    wordEval f (invertWord l) = (wordEval f l)⁻¹ := by
  induction l with
  | nil => simp [invertWord, wordEval]
  | cons p l ih =>
    rw [show invertWord (p :: l) = invertWord l ++ [(p.1,!p.2)] by simp [invertWord]]
    rw [wordEval_append, ih]
    rcases p with ⟨i,b⟩
    cases b <;> simp [wordEval, mul_inv_rev]

theorem wordEval_map {I G H : Type*} [Group G] [Group H]
    (φ : G →* H) (f : I → G) (l : SignedWord I) :
    wordEval (fun i => φ (f i)) l = φ (wordEval f l) := by
  induction l with
  | nil => simp [wordEval]
  | cons p l ih =>
    rcases p with ⟨i,b⟩
    cases b <;> simp [wordEval, ih]

def GroupTerm.toWord : GroupTerm → SignedWord Nat
  | .var i => [(i.val,true)]
  | .unit => []
  | .mul p q => p.toWord ++ q.toWord
  | .inv p => invertWord p.toWord

theorem GroupTerm.word_eval {G : Type*} [Group G] (f : Nat → G) (w : GroupTerm) :
    wordEval f w.toWord = w.eval (fun i => f i.val) := by
  induction w with
  | var i => simp [GroupTerm.toWord, GroupTerm.eval, wordEval]
  | unit => rfl
  | mul p q ihp ihq => simp [GroupTerm.toWord, GroupTerm.eval, wordEval_append, ihp, ihq]
  | inv p ih => simp [GroupTerm.toWord, GroupTerm.eval, wordEval_inverse, ih]

def fiberPerm {A : Type u} (s : YBEOps A) (hs : IsYBE s) (a : A) : Equiv.Perm A where
  toFun := fun x => s.rhoInv x a
  invFun := fun x => s.rho x a
  left_inv := fun x => hs.rho_rhoInv x a
  right_inv := fun x => hs.rhoInv_rho x a

def shiftVal {A : Type u} (f : Nat → A) (a : A) : Nat → A
  | 0 => a
  | n+1 => f n

def translate : SignedWord Nat → Term → Term
  | [], z => z
  | (i,b) :: l, z =>
    .app (if b then .rhoInv else .rho) (translate l z) (.var (i+1))

theorem translate_eval {A : Type u} (s : YBEOps A) (hs : IsYBE s)
    (v : Nat → A) (l : SignedWord Nat) (z : Term) :
    (translate l z).eval s v =
      wordEval (fun i => fiberPerm s hs (v (i+1))) l (z.eval s v) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,b⟩
    cases b <;>
      simp [translate, Term.eval, Op.apply, wordEval, ih, Equiv.Perm.mul_apply, fiberPerm]

def powerTerm (l : SignedWord Nat) : Nat → Term → Term
  | 0, z => z
  | n+1, z => translate l (powerTerm l n z)

theorem power_eval {A : Type u} (s : YBEOps A) (hs : IsYBE s)
    (v : Nat → A) (l : SignedWord Nat) (n : Nat) (z : Term) :
    (powerTerm l n z).eval s v =
      (wordEval (fun i => fiberPerm s hs (v (i+1))) l ^ n) (z.eval s v) := by
  induction n with
  | zero => simp [powerTerm]
  | succ n ih =>
    rw [powerTerm, translate_eval s hs, ih, pow_succ', Equiv.Perm.mul_apply]

def TransferClass : Set Equation :=
  { e | ∃ l : SignedWord Nat, e = (powerTerm l 1009 (.var 0), .var 0) }

def separatingEquation (w : GroupTerm) : Equation :=
  (translate w.toWord (.var 0), .var 0)

def genGroup {A : Type u} (s : YBEOps A) (hs : IsYBE s) (f : Nat → A) :
    Subgroup (Equiv.Perm A) where
  carrier := {g | ∃ l : SignedWord Nat, wordEval (fun i => fiberPerm s hs (f i)) l = g}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro a b ⟨l, rfl⟩ ⟨k, rfl⟩
    exact ⟨l ++ k, wordEval_append (fun i => fiberPerm s hs (f i)) l k⟩
  inv_mem' := by
    rintro a ⟨l, rfl⟩
    exact ⟨invertWord l, wordEval_inverse (fun i => fiberPerm s hs (f i)) l⟩

def generator {A : Type u} (s : YBEOps A) (hs : IsYBE s) (f : Nat → A) (i : Nat) :
    genGroup s hs f :=
  ⟨fiberPerm s hs (f i), ⟨[(i,true)], by simp [wordEval]⟩⟩

theorem generated_exponent {A : Type u} (s : YBEOps A) (hs : IsYBE s) (f : Nat → A)
    (hc : SatisfiesAll s TransferClass) :
    exponentCondition (genGroup s hs f) := by
  intro g
  apply Subtype.ext
  change (g.val : Equiv.Perm A)^1009 = 1
  obtain ⟨l, hl⟩ := g.property
  rw [← hl]
  ext a
  have he : (powerTerm l 1009 (.var 0), .var 0) ∈ TransferClass := ⟨l,rfl⟩
  have hh := hc _ he (shiftVal f a)
  change (powerTerm l 1009 (.var 0)).eval s (shiftVal f a) = a at hh
  rw [power_eval s hs] at hh
  exact hh

theorem finite_transfer (w : GroupTerm)
    (hfinite : ∀ (G : Type u) [Group G] [Finite G],
      exponentCondition G → ∀ v : Fin 2 → G, w.eval v = 1) :
    ∀ (A : Type u) (s : YBEOps A) [Finite A],
      Nonempty A → IsYBE s → SatisfiesAll s TransferClass →
      Satisfies s (separatingEquation w) := by
  intro A s _ _ hs hc v
  classical
  letI : Fintype A := Fintype.ofFinite A
  let f : Nat → A := fun i => v (i+1)
  have he := generated_exponent s hs f hc
  have hw := hfinite (genGroup s hs f) he (fun i => generator s hs f i.val)
  have hp : wordEval (fun i => fiberPerm s hs (f i)) w.toWord = 1 := by
    calc
      _ = (genGroup s hs f).subtype (wordEval (generator s hs f) w.toWord) :=
        wordEval_map (genGroup s hs f).subtype (generator s hs f) w.toWord
      _ = 1 := by rw [GroupTerm.word_eval, hw, map_one]
  change (translate w.toWord (.var 0)).eval s v = v 0
  rw [translate_eval s hs]
  change wordEval (fun i => fiberPerm s hs (f i)) w.toWord (v 0) = v 0
  rw [hp]
  rfl

structure Representation (G : Type u) [Group G] where
  A : Type u
  ops : YBEOps A
  lawful : IsYBE ops
  label : A → G
  anchor : G → A
  anchor_label : ∀ g, label (anchor g) = g
  action : G →* Equiv.Perm A
  fiber_action : ∀ a, fiberPerm ops lawful a = action (label a)
  faithful : Function.Injective action

theorem model_class {G : Type u} [Group G] (m : Representation G)
    (hexp : exponentCondition G) : SatisfiesAll m.ops TransferClass := by
  intro e he
  rcases he with ⟨l, rfl⟩
  intro v
  change (powerTerm l 1009 (.var 0)).eval m.ops v = v 0
  rw [power_eval m.ops m.lawful]
  change (wordEval (fun i => fiberPerm m.ops m.lawful (v (i+1))) l ^ 1009) (v 0) = v 0
  simp only [m.fiber_action]
  rw [wordEval_map m.action, ← map_pow, hexp, map_one]
  rfl

theorem model_failure {G : Type u} [Group G] (m : Representation G)
    (w : GroupTerm) (v : Fin 2 → G) (bad : w.eval v ≠ 1) :
    ¬ Satisfies m.ops (separatingEquation w) := by
  classical
  let f : Nat → G := fun i => if h : i < 2 then v ⟨i,h⟩ else 1
  have hf (i : Fin 2) : f i.val = v i := by
    change (if h : i.val < 2 then v ⟨i.val,h⟩ else 1) = v i
    rw [dif_pos i.isLt]
  let g : Nat → m.A := fun i => m.anchor (f i)
  have hp : wordEval (fun i => fiberPerm m.ops m.lawful (g i)) w.toWord =
      m.action (w.eval v) := by
    calc
      _ = wordEval (fun i => m.action (f i)) w.toWord := by
        congr 1
        funext i
        rw [m.fiber_action]
        exact congrArg m.action (m.anchor_label (f i))
      _ = m.action (wordEval f w.toWord) := wordEval_map m.action f w.toWord
      _ = m.action (w.eval v) := by
        rw [GroupTerm.word_eval, show (fun i : Fin 2 => f i.val) = v from funext hf]
  intro h
  apply bad
  apply m.faithful
  rw [map_one]
  ext a
  have hh := h (shiftVal g a)
  change (translate w.toWord (.var 0)).eval m.ops (shiftVal g a) = a at hh
  rw [translate_eval m.ops m.lawful] at hh
  change wordEval (fun i => fiberPerm m.ops m.lawful (g i)) w.toWord a = a at hh
  rw [hp] at hh
  exact hh

theorem conditional_transfer (dummy : Type u)
    (rep : ∀ (G : Type u) [Group G], Representation G)
    (h : BurnsideSeparation dummy) : Target dummy := by
  obtain ⟨w, hfinite, hbad⟩ := h
  obtain ⟨G, inst, hG⟩ := hbad
  letI : Group G := inst
  obtain ⟨hexp, v, hv⟩ := hG
  let m := rep G
  exact ⟨TransferClass, separatingEquation w, finite_transfer w hfinite,
    ⟨m.A, m.ops, ⟨m.anchor 1⟩, m.lawful, model_class m hexp, model_failure m w v hv⟩⟩

#print axioms conditional_transfer

end Heldout
