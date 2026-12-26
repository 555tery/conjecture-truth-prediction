import LatticeMachine

/-! A single action permutation conjugates the entire partial transition
    system, including invalid traces and states with many outstanding goals. -/
namespace ProofDynamics.LatticeProof
set_option autoImplicit false
open Expr

def dual : Expr → Expr
  | var i => var i
  | join x y => meet (dual x) (dual y)
  | meet x y => join (dual x) (dual y)

def mirror (s : State) : State := s.map (fun p => (dual p.2, dual p.1))

def key : Rule → Rule
  | .atom => .atom
  | .bothL => .bothR
  | .bothR => .bothL
  | .fstL => .fstR
  | .fstR => .fstL
  | .sndL => .sndR
  | .sndR => .sndL

@[simp] theorem dual_twice (x : Expr) : dual (dual x) = x := by
  induction x <;> simp_all [dual]

@[simp] theorem mirror_twice (s : State) : mirror (mirror s) = s := by
  induction s with
  | nil => rfl
  | cons p s ih => simpa [mirror] using congrArg (List.cons p) ih

@[simp] theorem twice (a : Rule) : key (key a) = a := by cases a <;> rfl

def perm : Equiv.Perm Rule := ⟨key, key, twice, twice⟩

@[simp] theorem map_twice (w : List Rule) : (w.map key).map key = w := by
  induction w <;> simp_all

theorem conjugate (a : Rule) (s : State) :
    step (key a) (mirror s) = (step a s).map mirror := by
  match s with
  | [] => cases a <;> rfl
  | (x,y)::s =>
    cases a <;> cases x <;> cases y <;> try rfl
    rename_i i j
    by_cases h : i = j
    · subst j; simp [key, mirror, step, dual]
    · simp [key, mirror, step, dual, h, Ne.symm h]

theorem transport (w : List Rule) (s : State) :
    run (w.map key) (mirror s) = (run w s).map mirror := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, run, conjugate, run]
    cases step a s with
    | none => rfl
    | some t => exact ih t

theorem transport_iff (w : List Rule) (s : State) :
    run (w.map key) (mirror s) = some [] ↔ run w s = some [] := by
  constructor
  · intro h
    have r := transport (w.map key) (mirror s)
    rw [map_twice, mirror_twice, h] at r
    exact r
  · intro h
    rw [transport, h]
    rfl

/-- All successful traces form a space, not just a selected proof. -/
def traces (s : State) := {w : List Rule // run w s = some []}

def iso (s : State) : traces s ≃ traces (mirror s) where
  toFun w := ⟨w.val.map key, (transport_iff w.val s).mpr w.property⟩
  invFun w := ⟨w.val.map key, by
    simpa only [mirror_twice] using (transport_iff w.val (mirror s)).mpr w.property⟩
  left_inv w := Subtype.ext (map_twice _)
  right_inv w := Subtype.ext (map_twice _)

/-- Hamming distance with an extra end-of-trace symbol. Equivalent to
    half the squared Euclidean distance between padded one-hot traces. -/
def gap : List Rule → List Rule → Nat
  | [], y => y.length
  | _::xs, [] => xs.length + 1
  | x::xs, y::ys => (if x = y then 0 else 1) + gap xs ys

theorem isometry (u v : List Rule) : gap (u.map key) (v.map key) = gap u v := by
  induction u generalizing v with
  | nil => simp [gap]
  | cons a u ih =>
    cases v with
    | nil => simp [gap]
    | cons b v =>
      have k : key a = key b ↔ a = b := (Function.Involutive.injective twice).eq_iff
      simp [gap, ih, k]

theorem same_budget (s : State) (n : Nat) :
    (∃ w : List Rule, w.length ≤ n ∧ run w (mirror s) = some []) ↔
     ∃ w : List Rule, w.length ≤ n ∧ run w s = some [] := by
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨w.map key, by simpa using h, by
      simpa only [mirror_twice] using (transport_iff w (mirror s)).mpr e⟩
  · rintro ⟨w,h,e⟩
    exact ⟨w.map key, by simpa using h, (transport_iff w s).mpr e⟩

#print axioms conjugate
#print axioms transport
#print axioms iso
#print axioms isometry
#print axioms same_budget
end ProofDynamics.LatticeProof
