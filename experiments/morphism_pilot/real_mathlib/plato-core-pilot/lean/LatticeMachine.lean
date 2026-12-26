import LatticeCalculus

/-! An executable machine for the calculus. One symbol acts on the leftmost
    outstanding obligation. Invalid instructions fail, including at an empty
    state. Every goal is retained. Traces are not automatically shortened. -/
namespace ProofDynamics.LatticeProof
set_option autoImplicit false

open Expr

abbrev Goal := Expr × Expr
abbrev State := List Goal
inductive Rule where
  | atom | bothL | bothR | fstL | sndL | fstR | sndR
deriving Repr, DecidableEq

def step : Rule → State → Option State
  | .atom, (var i, var j) :: s => if i = j then some s else none
  | .bothL, (join x y, z) :: s => some ((x,z) :: (y,z) :: s)
  | .bothR, (x, meet y z) :: s => some ((x,y) :: (x,z) :: s)
  | .fstL, (meet x _, z) :: s => some ((x,z) :: s)
  | .sndL, (meet _ y, z) :: s => some ((y,z) :: s)
  | .fstR, (x, join y _) :: s => some ((x,y) :: s)
  | .sndR, (x, join _ z) :: s => some ((x,z) :: s)
  | _, _ => none

def run : List Rule → State → Option State
  | [], s => some s
  | a::w, s => (step a s).bind (run w)

theorem append_run (a b : List Rule) (s : State) :
    run (a ++ b) s = (run a s).bind (run b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append, run]
    cases step x s with
    | none => rfl
    | some t => exact ih t

def Good : State → Prop
  | [] => True
  | (x,y)::s => Pr x y ∧ Good s

theorem pull {a : Rule} {s t : State} (h : step a s = some t) (ok : Good t) : Good s := by
  match s with
  | [] => exact True.intro
  | (x,y)::s =>
    cases a <;> cases x <;> cases y <;> simp [step] at h
    all_goals
      rcases h with ⟨e₁, e₂⟩
      subst_vars
      simp only [Good] at ok ⊢
      first
      | exact ⟨.atom _, ok⟩
      | exact ⟨.bothL ok.1 ok.2.1, ok.2.2⟩
      | exact ⟨.bothR ok.1 ok.2.1, ok.2.2⟩
      | exact ⟨.fstL ok.1, ok.2⟩
      | exact ⟨.sndL ok.1, ok.2⟩
      | exact ⟨.fstR ok.1, ok.2⟩
      | exact ⟨.sndR ok.1, ok.2⟩

theorem accepted {s : State} {w : List Rule} (h : run w s = some []) : Good s := by
  induction w generalizing s with
  | nil =>
    simp [run] at h
    subst s
    exact True.intro
  | cons a w ih =>
    rw [run] at h
    cases k : step a s with
    | none => simp [k] at h
    | some t =>
      rw [k] at h
      exact pull k (ih h)

theorem compile {x y : Expr} (h : Pr x y) :
    ∃ w, ∀ s, run w ((x,y)::s) = some s := by
  induction h with
  | atom i => exact ⟨[.atom], fun s => by simp [step, run]⟩
  | bothL _ _ h k =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := k
    exact ⟨.bothL::(u ++ v), fun s => by simp [step, run, append_run, hu, hv]⟩
  | bothR _ _ h k =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := k
    exact ⟨.bothR::(u ++ v), fun s => by simp [step, run, append_run, hu, hv]⟩
  | fstL _ h => obtain ⟨w, hw⟩ := h; exact ⟨.fstL::w, fun s => hw s⟩
  | sndL _ h => obtain ⟨w, hw⟩ := h; exact ⟨.sndL::w, fun s => hw s⟩
  | fstR _ h => obtain ⟨w, hw⟩ := h; exact ⟨.fstR::w, fun s => hw s⟩
  | sndR _ h => obtain ⟨w, hw⟩ := h; exact ⟨.sndR::w, fun s => hw s⟩

theorem language (x y : Expr) :
    (∃ w, run w [(x,y)] = some []) ↔
      ∀ (L : Type) [Lattice L] (v : Nat → L), eval v x ≤ eval v y := by
  rw [← complete]
  constructor
  · rintro ⟨w,h⟩
    exact (accepted h).1
  · intro h
    obtain ⟨w,hw⟩ := compile h
    exact ⟨w, hw []⟩

#print axioms language
end ProofDynamics.LatticeProof
