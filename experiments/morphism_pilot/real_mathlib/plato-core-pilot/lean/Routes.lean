import DualKey
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.NAry

/-! Occurrence geometry for module laws. Paths name distinct leaf
    occurrences even when two leaves have the same variable. A route
    chooses one branch at each join and both at each meet. Assigning
    vectors to leaves with a common sum along every dual route captures
    the equalities imposed by a submodule membership derivation. -/
namespace ProofDynamics.LatticeProof.LinearKey
open Expr
set_option autoImplicit false

abbrev Path := List Bool
abbrev Route := Finset Path

def side (b : Bool) (s : Route) := s.image (b :: ·)
def branches (s t : Route) := side false s ∪ side true t

def ports : Expr → Route
  | var _ => {[]}
  | meet a b | join a b => branches (ports a) (ports b)

def label : Expr → Path → Nat
  | var i, _ => i
  | meet a _ , false :: p | join a _, false :: p => label a p
  | meet _ b , true :: p | join _ b, true :: p => label b p
  | _, [] => 0

def routes : Expr → Finset Route
  | var _ => {{[]}}
  | meet a b => Finset.image₂ branches (routes a) (routes b)
  | join a b => (routes a).image (side false) ∪ (routes b).image (side true)

@[simp] theorem ports_dual (x : Expr) : ports (dual x) = ports x := by
  induction x <;> simp_all [ports,dual]

@[simp] theorem label_dual (x : Expr) : label (dual x) = label x := by
  induction x with
  | var => rfl
  | meet x y i j | join x y i j =>
    funext p
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp [dual,label,i,j]

@[simp] theorem mem_side (a b : Bool) (p : Path) (s : Route) :
    (a :: p) ∈ side b s ↔ a = b ∧ p ∈ s := by
  simp [side,eq_comm,and_comm]

@[simp] theorem left_mem (p : Path) (s t : Route) :
    (false :: p) ∈ branches s t ↔ p ∈ s := by simp [branches]

@[simp] theorem right_mem (p : Path) (s t : Route) :
    (true :: p) ∈ branches s t ↔ p ∈ t := by simp [branches]

theorem some_route (x : Expr) : (routes x).Nonempty := by
  induction x with
  | var => exact ⟨_,Finset.mem_singleton_self _⟩
  | meet _ _ a b =>
    obtain ⟨s,hs⟩ := a
    obtain ⟨t,ht⟩ := b
    exact ⟨_,Finset.mem_image₂.mpr ⟨s,hs,t,ht,rfl⟩⟩
  | join _ _ a _ =>
    obtain ⟨s,hs⟩ := a
    exact ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)⟩

theorem inside {x : Expr} {s : Route} (h : s ∈ routes x) : s ⊆ ports x := by
  induction x generalizing s with
  | var i => simp [routes] at h; rw [h]; exact Finset.Subset.refl _
  | meet _ _ a b =>
    obtain ⟨l,hl,r,hr,rfl⟩ := Finset.mem_image₂.mp h
    exact Finset.union_subset_union (Finset.image_subset_image (a hl))
      (Finset.image_subset_image (b hr))
  | join _ _ a b =>
    rcases Finset.mem_union.mp h with l|r
    · obtain ⟨s,e,rfl⟩ := Finset.mem_image.mp l
      exact Finset.Subset.trans (Finset.image_subset_image (a e)) Finset.subset_union_left
    · obtain ⟨s,e,rfl⟩ := Finset.mem_image.mp r
      exact Finset.Subset.trans (Finset.image_subset_image (b e)) Finset.subset_union_right

variable {M : Type*} [AddCommGroup M] {x y : Expr} {u : M} {f : Path → M}

def branch (b : Bool) (f : Path → M) := fun p : Path => f (b :: p)

theorem side_sum (b : Bool) (s : Route) (f : Path → M) :
    ∑ p ∈ side b s, f p = ∑ p ∈ s, f (b :: p) :=
  Finset.sum_image (fun _ _ _ _ e => (List.cons.inj e).2)

theorem branch_sum (s t : Route) (f : Path → M) :
    ∑ p ∈ branches s t, f p = (∑ p ∈ s, f (false :: p)) + ∑ p ∈ t, f (true :: p) := by
  have d : Disjoint (side false s) (side true t) := by
    rw [Finset.disjoint_left]
    intro p h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    simp
  rw [branches,Finset.sum_union d,side_sum,side_sum]

def Flow (x : Expr) (f : Path → M) (u : M) :=
  ∀ s ∈ routes (dual x), ∑ p ∈ s, f p = u

theorem zero_flow (x : Expr) : Flow x (fun _ => (0 : M)) 0 := by
  intro s h
  simp

@[simp] theorem flow_var (i : Nat) : Flow (var i) f u ↔ f [] = u := by
  simp [Flow,dual,routes]

theorem flow_meet : Flow (meet x y) f u ↔
    Flow x (branch false f) u ∧ Flow y (branch true f) u := by
  constructor
  · intro h
    constructor
    · intro s hs
      simpa only [side_sum,branch] using
        h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩))
    · intro s hs
      simpa only [side_sum,branch] using
        h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩))
  · rintro ⟨l,r⟩ s hs
    rcases Finset.mem_union.mp hs with hl|hr
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hl
      rw [side_sum]; exact l _ ht
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
      rw [side_sum]; exact r _ ht

theorem flow_join : Flow (join x y) f u ↔ ∃ a b : M, a + b = u ∧
    Flow x (branch false f) a ∧ Flow y (branch true f) b := by
  constructor
  · intro h
    have all : ∀ s ∈ routes (dual x), ∀ t ∈ routes (dual y),
        (∑ p ∈ s, f (false :: p)) + ∑ p ∈ t, f (true :: p) = u := by
      intro s hs t ht
      rw [← branch_sum]
      exact h _ (Finset.mem_image₂.mpr ⟨s,hs,t,ht,rfl⟩)
    obtain ⟨s,hs⟩ := some_route (dual x)
    obtain ⟨t,ht⟩ := some_route (dual y)
    refine ⟨_,_,all s hs t ht,?_,?_⟩
    · exact fun r hr => add_right_cancel ((all r hr t ht).trans (all s hs t ht).symm)
    · exact fun r hr => add_left_cancel ((all s hs r hr).trans (all s hs t ht).symm)
  · rintro ⟨a,b,rfl,l,r⟩ s hs
    obtain ⟨t,ht,v,hv,rfl⟩ := Finset.mem_image₂.mp hs
    rw [branch_sum]
    exact congrArg₂ (· + ·) (l _ ht) (r _ hv)

variable {R : Type*} [Ring R]

/-- A route itself supplies a unit flow on the same expression. -/
theorem unit_flow {s : Route} (hs : s ∈ routes x) :
    Flow x (fun p => if p ∈ s then (1 : R) else 0) 1 := by
  induction x generalizing s with
  | var i => simp [routes] at hs; simp [hs]
  | meet a b l r =>
    obtain ⟨s,hleft,t,ht,rfl⟩ := Finset.mem_image₂.mp hs
    rw [flow_meet]
    unfold branch; simpa using And.intro (l hleft) (r ht)
  | join a b l r =>
    rw [flow_join]
    rcases Finset.mem_union.mp hs with hl|hr
    · obtain ⟨s,hleft,rfl⟩ := Finset.mem_image.mp hl
      refine ⟨1,0,add_zero _,?_⟩
      unfold branch; simpa using And.intro (l hleft) (zero_flow (M := R) b)
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
      refine ⟨0,1,zero_add _,?_⟩
      unfold branch; simpa using And.intro (zero_flow (M := R) a) (r ht)

/-- Conservation at a cut. No division or scalar commutativity. -/
theorem pairing [Module R M] {w : Path → R} {k : R}
    (h : Flow x f u) (hw : Flow (dual x) w k) :
    ∑ p ∈ ports x, w p • f p = k • u := by
  induction x generalizing f u w k with
  | var i =>
    rw [dual,flow_var] at hw
    rw [flow_var] at h
    simp [ports,h,hw]
  | meet a b l r =>
    rw [flow_meet] at h
    rw [dual,flow_join] at hw
    obtain ⟨i,j,rfl,hi,hj⟩ := hw
    rw [ports,branch_sum,add_smul]
    exact congrArg₂ (· + ·) (l h.1 hi) (r h.2 hj)
  | join a b l r =>
    rw [flow_join] at h
    rw [dual,flow_meet] at hw
    obtain ⟨i,j,rfl,hi,hj⟩ := h
    rw [ports,branch_sum,smul_add]
    exact congrArg₂ (· + ·) (l hi hw.1) (r hj hw.2)

#print axioms unit_flow
#print axioms pairing

#print axioms flow_meet
#print axioms flow_join
end ProofDynamics.LatticeProof.LinearKey
