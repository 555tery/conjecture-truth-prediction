import Routes
import Mathlib.LinearAlgebra.Span.Basic

/-! Linear certificates for submodule inclusions. A successful key
    is a matrix on leaf occurrences, zero between distinct labels.
    Each source route × dual target route must sum to 1. These are
    finite equations over R. No field assumption. For noncommutative
    rings use left modules, with coefficients acting on the left. -/
namespace ProofDynamics.LatticeProof.LinearKey
open Expr
set_option autoImplicit false
universe u v
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
         {x y : Expr} {f : Path → M} {a : M} {v : Nat → Submodule R M}

def glue (l r : Path → M) : Path → M
  | [] => 0
  | false :: p => l p
  | true :: p => r p

def Located (x : Expr) (v : Nat → Submodule R M) (f : Path → M) :=
  ∀ p ∈ ports x, f p ∈ v (label x p)

private theorem located_pair : Located (meet x y) v f ↔
    Located x v (branch false f) ∧ Located y v (branch true f) := by
  refine ⟨fun h => ⟨?_,?_⟩,?_⟩
  · exact fun p hp => h (false :: p) ((left_mem _ _ _).mpr hp)
  · exact fun p hp => h (true :: p) ((right_mem _ _ _).mpr hp)
  · rintro ⟨l,r⟩ p hp
    rcases Finset.mem_union.mp hp with a|b
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp a
      exact l _ hq
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp b
      exact r _ hq

private theorem located_join : Located (join x y) v f ↔
    Located x v (branch false f) ∧ Located y v (branch true f) := by
  have e : label (join x y) = label (meet x y) := by
    funext p
    cases p with
    | nil => rfl
    | cons b p => cases b <;> rfl
  exact (show Located (join x y) v f ↔ Located (meet x y) v f from by
    simp only [Located,ports,e]).trans located_pair

theorem membership (x : Expr) (v : Nat → Submodule R M) (a : M) :
    a ∈ eval v x ↔ ∃ f, Flow x f a ∧ Located x v f := by
  induction x generalizing a with
  | var i =>
    constructor
    · intro h
      refine ⟨fun _ => a,(flow_var i).mpr rfl,?_⟩
      exact fun _ _ => h
    · rintro ⟨f,h,l⟩
      rw [← (flow_var i).mp h]
      exact l [] (Finset.mem_singleton_self _)
  | meet x y l r =>
    rw [eval,Submodule.mem_inf,l,r]
    constructor
    · rintro ⟨⟨f,h,e⟩,⟨g,k,b⟩⟩
      exact ⟨glue f g,flow_meet.mpr ⟨h,k⟩,located_pair.mpr ⟨e,b⟩⟩
    · rintro ⟨f,h,e⟩
      obtain ⟨u,v⟩ := flow_meet.mp h
      obtain ⟨a,b⟩ := located_pair.mp e
      exact ⟨⟨_,u,a⟩,⟨_,v,b⟩⟩
  | join x y l r =>
    rw [eval,Submodule.mem_sup]
    constructor
    · rintro ⟨u,hu,w,hw,rfl⟩
      obtain ⟨f,h,e⟩ := (l u).mp hu
      obtain ⟨g,k,b⟩ := (r w).mp hw
      exact ⟨glue f g,flow_join.mpr ⟨_,_,rfl,h,k⟩,located_join.mpr ⟨e,b⟩⟩
    · rintro ⟨f,h,e⟩
      obtain ⟨u,w,rfl,b,c⟩ := flow_join.mp h
      obtain ⟨p,q⟩ := located_join.mp e
      exact ⟨_,(l u).mpr ⟨_,b,p⟩,_,(r w).mpr ⟨_,c,q⟩,rfl⟩

abbrev Table (R : Type*) := Path → Path → R

structure Cert (x y : Expr) (C : Table R) : Prop where
  support : ∀ p ∈ ports x, ∀ q ∈ ports y, label x p ≠ label y q → C p q = 0
  balance : ∀ s ∈ routes x, ∀ t ∈ routes (dual y), ∑ p ∈ s, ∑ q ∈ t, C p q = 1

variable {C : Table R}

def transpose (C : Table R) : Table R := fun q p => C p q

theorem Cert.dualize (h : Cert x y C) : Cert (dual y) (dual x) (transpose C) := by
  constructor
  · simp only [ports_dual,label_dual]
    exact fun q hq p hp e => h.support p hp q hq (Ne.symm e)
  · simp only [dual_twice]
    intro t ht s hs
    rw [Finset.sum_comm]
    exact h.balance s hs t ht

theorem Cert.change {S : Type*} [Ring S] (h : Cert x y C) (φ : R →+* S) :
    Cert x y (fun p q => φ (C p q)) := by
  constructor
  · intro p hp q hq e
    rw [h.support p hp q hq e,map_zero]
  · intro s hs t ht
    simpa only [map_sum,map_one] using congrArg φ (h.balance s hs t ht)

def send (x : Expr) (C : Table R) (f : Path → M) (q : Path) :=
  ∑ p ∈ ports x, C p q • f p

theorem Cert.move (h : Cert x y C) (flow : Flow x f a) :
    Flow y (send x C f) a := by
  intro t ht
  have wt : Flow (dual x) (fun p => ∑ q ∈ t, C p q) 1 := by
    rw [Flow,dual_twice]
    exact fun s hs => h.balance s hs t ht
  unfold send
  rw [Finset.sum_comm]
  simpa only [Finset.sum_smul,one_smul] using pairing flow wt

theorem Cert.locate (h : Cert x y C) (loc : Located x v f) : Located y v (send x C f) := by
  intro q hq
  apply Submodule.sum_mem
  intro p hp
  by_cases e : label x p = label y q
  · rw [← e]
    exact Submodule.smul_mem _ _ (loc _ hp)
  · rw [h.support p hp q hq e,zero_smul]
    exact Submodule.zero_mem _

theorem Cert.sound (h : Cert x y C) (v : Nat → Submodule R M) : eval v x ≤ eval v y := by
  intro a ha
  obtain ⟨f,k,l⟩ := (membership x v a).mp ha
  exact (membership y v a).mpr ⟨_,h.move k,h.locate l⟩

#print axioms membership
#print axioms Cert.dualize
#print axioms Cert.change
#print axioms Cert.move
#print axioms Cert.sound
end ProofDynamics.LatticeProof.LinearKey
