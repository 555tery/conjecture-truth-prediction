import MatrixKey

/-! Route sets can be exponentially large. Keep at most one plus
    the number of joins. Equality of sums on these tests suffices
    over every additive commutative group. -/
namespace ProofDynamics.LatticeProof.LinearKey
open Expr
set_option autoImplicit false

def joins : Expr → Nat
  | var _ => 0
  | meet a b => joins a + joins b
  | join a b => joins a + joins b + 1

def anchor : Expr → Route
  | var _ => {[]}
  | meet a b => branches (anchor a) (anchor b)
  | join a _ => side false (anchor a)

def basis : Expr → Finset Route
  | var _ => {{[]}}
  | meet a b => (basis a).image (fun s => branches s (anchor b)) ∪
      (basis b).image (fun t => branches (anchor a) t)
  | join a b => (basis a).image (side false) ∪ (basis b).image (side true)

theorem anchor_mem (x : Expr) : anchor x ∈ basis x := by
  induction x with
  | var => simp [anchor,basis]
  | meet _ _ l _ | join _ _ l _ =>
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,l,rfl⟩)

theorem subroutes (x : Expr) : basis x ⊆ routes x := by
  induction x with
  | var => exact Finset.Subset.refl _
  | meet a b l r =>
    intro s e
    rcases Finset.mem_union.mp e with p|q
    · obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp p
      exact Finset.mem_image₂.mpr ⟨_,l h,_,r (anchor_mem b),rfl⟩
    · obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp q
      exact Finset.mem_image₂.mpr ⟨_,l (anchor_mem a),_,r h,rfl⟩
  | join _ _ l r =>
    exact Finset.union_subset_union
      (Finset.image_subset_image l) (Finset.image_subset_image r)

theorem basis_bound (x : Expr) : (basis x).card ≤ joins x + 1 := by
  have aux : ∀ (a b : Expr) (f g : Route → Route), (basis a).card ≤ joins a + 1 →
      (basis b).card ≤ joins b + 1 →
      ((basis a).image f ∪ (basis b).image g).card +
        ((basis a).image f ∩ (basis b).image g).card ≤ joins a + joins b + 2 := by
    intro a b f g l r
    have u := Finset.card_image_le (s := basis a) (f := f)
    have w := Finset.card_image_le (s := basis b) (f := g)
    rw [Finset.card_union_add_card_inter]
    omega
  induction x with
  | var => simp [basis,joins]
  | meet a b l r =>
    let f := fun s => branches s (anchor b)
    let g := fun t => branches (anchor a) t
    have z := aux a b f g l r
    have k : 0 < ((basis a).image f ∩ (basis b).image g).card :=
      Finset.card_pos.mpr ⟨anchor (meet a b),Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨_,anchor_mem a,rfl⟩,Finset.mem_image.mpr ⟨_,anchor_mem b,rfl⟩⟩⟩
    change ((basis a).image f ∪ (basis b).image g).card ≤ joins a + joins b + 1
    omega
  | join a b l r =>
    have z := aux a b (side false) (side true) l r
    rw [basis,joins]
    omega

theorem test_routes {M : Type*} [AddCommGroup M] (x : Expr) (f : Path → M) (k : M)
    (tests : ∀ s ∈ basis x, ∑ p ∈ s, f p = k) :
    ∀ s ∈ routes x, ∑ p ∈ s, f p = k := by
  induction x generalizing f k with
  | var => exact tests
  | join a b l r =>
    have ls : ∀ s ∈ basis a, ∑ p ∈ s, branch false f p = k := by
      intro s hs
      simpa [side_sum,branch] using
        tests _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩))
    have rs : ∀ s ∈ basis b, ∑ p ∈ s, branch true f p = k := by
      intro s hs
      simpa [side_sum,branch] using
        tests _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩))
    intro s h
    rcases Finset.mem_union.mp h with hl|hr
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
      rw [side_sum]; exact l _ _ ls _ hs
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
      rw [side_sum]; exact r _ _ rs _ hs
  | meet a b l r =>
    let u := ∑ p ∈ anchor a, branch false f p
    let v := ∑ p ∈ anchor b, branch true f p
    have e : u + v = k := (branch_sum _ _ f).symm.trans (tests _ (anchor_mem (meet a b)))
    have ls : ∀ s ∈ basis a, ∑ p ∈ s, branch false f p = u := by
      intro s hs
      apply add_right_cancel (b := v)
      exact ((branch_sum _ _ f).symm.trans (tests _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)))).trans e.symm
    have rs : ∀ s ∈ basis b, ∑ p ∈ s, branch true f p = v := by
      intro s hs
      apply add_left_cancel (a := u)
      exact ((branch_sum _ _ f).symm.trans (tests _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)))).trans e.symm
    intro s h
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_image₂.mp h
    rw [branch_sum]
    exact (congrArg₂ (· + ·) (l _ _ ls _ hi) (r _ _ rs _ hj)).trans e

/-- Finite rectangular equations suffice. -/
theorem from_basis {R : Type*} [Ring R] {x y : Expr} {C : Table R}
    (support : ∀ p ∈ ports x, ∀ q ∈ ports y, label x p ≠ label y q → C p q = 0)
    (balance : ∀ s ∈ basis x, ∀ t ∈ basis (dual y), ∑ p ∈ s, ∑ q ∈ t, C p q = 1) :
    Cert x y C := by
  refine ⟨support,?_⟩
  intro s hs t ht
  refine test_routes x (fun p => ∑ q ∈ t, C p q) 1 ?_ s hs
  intro r hr
  rw [Finset.sum_comm]
  refine test_routes (dual y) (fun q => ∑ p ∈ r, C p q) 1 ?_ t ht
  intro u hu
  rw [Finset.sum_comm]
  exact balance _ hr _ hu

#print axioms basis_bound
#print axioms test_routes
#print axioms from_basis
end ProofDynamics.LatticeProof.LinearKey
