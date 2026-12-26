import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Lattice

/-! A cut-free calculus for inequalities in arbitrary lattices.
    Soundness, admissibility of cut and a free-lattice completeness proof.
    Only variables, binary infimum and binary supremum. -/
namespace ProofDynamics.LatticeProof

set_option autoImplicit false

inductive Expr where
  | var (i : Nat)
  | meet (x y : Expr)
  | join (x y : Expr)
deriving Repr, DecidableEq

open Expr

def eval {L : Type*} [Lattice L] (v : Nat → L) : Expr → L
  | var n => v n
  | meet x y => eval v x ⊓ eval v y
  | join x y => eval v x ⊔ eval v y

inductive Pr : Expr → Expr → Prop where
  | atom (i : Nat) : Pr (var i) (var i)
  | bothL {x y z} : Pr x z → Pr y z → Pr (join x y) z
  | bothR {x y z} : Pr x y → Pr x z → Pr x (meet y z)
  | fstL {x y z} : Pr x z → Pr (meet x y) z
  | sndL {x y z} : Pr y z → Pr (meet x y) z
  | fstR {x y z} : Pr x y → Pr x (join y z)
  | sndR {x y z} : Pr x z → Pr x (join y z)

variable {x y z : Expr}

theorem sound {L : Type*} [Lattice L] (v : Nat → L) (h : Pr x y) :
    eval v x ≤ eval v y := by
  induction h with
  | atom => exact le_rfl
  | bothL _ _ ha hb => exact sup_le ha hb
  | bothR _ _ ha hb => exact le_inf ha hb
  | fstL _ h => exact le_trans inf_le_left h
  | sndL _ h => exact le_trans inf_le_right h
  | fstR _ h => exact le_trans h le_sup_left
  | sndR _ h => exact le_trans h le_sup_right

theorem refl (x : Expr) : Pr x x := by
  induction x with
  | var i => exact .atom i
  | meet _ _ a b => exact .bothR (.fstL a) (.sndL b)
  | join _ _ a b => exact .bothL (.fstR a) (.sndR b)

/-- Eliminate cut. Principal cuts shrink the middle formula, while
    commuting conversions shrink one of the other two. -/
theorem cut {x y z : Expr} (p : Pr x y) (q : Pr y z) : Pr x z := by
  cases p with
  | atom => exact q
  | bothL a b => exact .bothL (cut a q) (cut b q)
  | fstL a => exact .fstL (cut a q)
  | sndL a => exact .sndL (cut a q)
  | bothR a b =>
    cases q with
    | fstL c => exact cut a c
    | sndL c => exact cut b c
    | bothR c d => exact .bothR (cut (.bothR a b) c) (cut (.bothR a b) d)
    | fstR c => exact .fstR (cut (.bothR a b) c)
    | sndR c => exact .sndR (cut (.bothR a b) c)
  | fstR a =>
    cases q with
    | bothL c _ => exact cut a c
    | bothR c d => exact .bothR (cut (.fstR a) c) (cut (.fstR a) d)
    | fstR c => exact .fstR (cut (.fstR a) c)
    | sndR c => exact .sndR (cut (.fstR a) c)
  | sndR a =>
    cases q with
    | bothL _ c => exact cut a c
    | bothR c d => exact .bothR (cut (.sndR a) c) (cut (.sndR a) d)
    | fstR c => exact .fstR (cut (.sndR a) c)
    | sndR c => exact .sndR (cut (.sndR a) c)
termination_by sizeOf x + sizeOf y + sizeOf z
decreasing_by
  all_goals
    subst_vars
    simp_wf
    omega

instance : Preorder Expr where
  le := Pr
  le_refl := refl
  le_trans _ _ _ := cut

abbrev Free := Antisymmetrization Expr (· ≤ ·)
def embed : Expr → Free := toAntisymmetrization (· ≤ ·)

theorem meetMono {a b c d : Expr} (h : Pr a b) (k : Pr c d) :
    Pr (meet a c) (meet b d) := .bothR (.fstL h) (.sndL k)

theorem joinMono {a b c d : Expr} (h : Pr a b) (k : Pr c d) :
    Pr (join a c) (join b d) := .bothL (.fstR h) (.sndR k)

def liftOp (op : Expr → Expr → Expr)
    (mono : ∀ {a b c d}, Pr a b → Pr c d → Pr (op a c) (op b d)) :
    Free → Free → Free := by
  refine Quotient.lift₂ (fun a b => embed (op a b)) ?_
  intro x y u v hx hy
  exact Quotient.sound ⟨mono hx.1 hy.1, mono hx.2 hy.2⟩

instance freeLattice : Lattice Free where
  sup := liftOp join joinMono
  inf := liftOp meet meetMono
  le_sup_left := by
    intro a b
    exact Quotient.inductionOn₂ a b fun x y => show Pr x (join x y) from .fstR (refl x)
  le_sup_right := by
    intro a b
    exact Quotient.inductionOn₂ a b fun x y => show Pr y (join x y) from .sndR (refl y)
  sup_le := by
    intro a b c
    exact Quotient.inductionOn₃ a b c fun x y z (p : Pr x z) (q : Pr y z) =>
      show Pr (join x y) z from .bothL p q
  inf_le_left := by
    intro a b
    exact Quotient.inductionOn₂ a b fun x y => show Pr (meet x y) x from .fstL (refl x)
  inf_le_right := by
    intro a b
    exact Quotient.inductionOn₂ a b fun x y => show Pr (meet x y) y from .sndL (refl y)
  le_inf := by
    intro a b c
    exact Quotient.inductionOn₃ a b c fun x y z (p : Pr x y) (q : Pr x z) =>
      show Pr x (meet y z) from .bothR p q

theorem evalFree (x : Expr) : eval (fun n => embed (var n)) x = embed x := by
  induction x with
  | var => rfl
  | meet _ _ a b => rw [eval, a, b]; rfl
  | join _ _ a b => rw [eval, a, b]; rfl

/-- Type 0 already suffices for completeness. Soundness works in any universe. -/
theorem complete : Pr x y ↔ ∀ (L : Type) [Lattice L] (v : Nat → L), eval v x ≤ eval v y := by
  constructor
  · exact fun h _ _ v => sound v h
  · intro all
    have h := all Free (fun i => embed (var i))
    rw [evalFree, evalFree] at h
    exact h

#print axioms cut
#print axioms complete
end ProofDynamics.LatticeProof
