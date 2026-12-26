import RouteBasis
import Mathlib.Algebra.Module.Pi

/-! Completeness of the rectangular certificate. For source x take
    one coordinate per test in basis x. Assign to each variable the
    span of the incidence vectors of its occurrences. This single
    valuation, determined by x alone, tests every right-hand side y.
    The ambient module is finite free, not necessarily a finite set. -/
namespace ProofDynamics.LatticeProof.LinearKey
open Expr
set_option autoImplicit false
universe u
variable {R : Type u} [Ring R] {x y : Expr}

abbrev Space (R : Type*) (x : Expr) := ↥(basis x) → R

def column (R : Type*) [Ring R] (x : Expr) (p : Path) : Space R x :=
  fun s => if p ∈ s.val then 1 else 0

def sample (R : Type*) [Ring R] (x : Expr) (i : Nat) : Submodule R (Space R x) :=
  Submodule.span R {w | ∃ p ∈ ports x, label x p = i ∧ column R x p = w}

theorem source (R : Type*) [Ring R] (x : Expr) : (1 : Space R x) ∈ eval (sample R x) x := by
  refine (membership _ _ _).mpr ⟨column R x,?_,?_⟩
  · intro t ht
    funext s
    rw [Finset.sum_apply]
    exact unit_flow (R := R) (subroutes x s.property) t ht
  · exact fun p hp => Submodule.subset_span ⟨p,hp,rfl,rfl⟩

def Coeff (x : Expr) (i : Nat) (w : Space R x) : Prop :=
  ∃ c : Path → R, (∀ p ∈ ports x, label x p ≠ i → c p = 0) ∧
    ∑ p ∈ ports x, c p • column R x p = w

theorem represent {i : Nat} {w : Space R x} (e : w ∈ sample R x i) : Coeff x i w := by
  refine Submodule.span_induction (p := fun z _ => Coeff x i z) ?_ ?_ ?_ ?_ e
  · rintro z ⟨p,hp,l,rfl⟩
    refine ⟨fun t => if t = p then 1 else 0,?_,?_⟩
    · intro t _ ne
      exact ite_eq_right (show t ≠ p from fun h => ne (h ▸ l))
    · simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',hp,ite_true]
  · exact ⟨fun _ => 0,fun _ _ _ => rfl,by simp⟩
  · rintro a b _ _ ⟨f,l,rfl⟩ ⟨g,r,rfl⟩
    refine ⟨fun p => f p + g p,?_,?_⟩
    · intro p hp ne
      simp only [l _ hp ne,r _ hp ne,zero_add]
    · simp only [add_smul,Finset.sum_add_distrib]
  · rintro a b _ ⟨f,l,rfl⟩
    refine ⟨fun p => a * f p,?_,?_⟩
    · intro p hp ne
      simp only [l _ hp ne,mul_zero]
    · simp only [mul_smul,Finset.smul_sum]

theorem coordinate (f : Path → R) (s : ↥(basis x)) :
    (∑ p ∈ ports x, f p • column R x p) s = ∑ p ∈ s.val, f p := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,column,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  have sub := inside (subroutes x s.property)
  rw [Finset.inter_eq_right.mpr sub]

/-- Read a matrix column from the span witness at each target port. -/
theorem recover (e : (1 : Space R x) ∈ eval (sample R x) y) :
    ∃ C : Table R, Cert x y C := by
  obtain ⟨w,flow,loc⟩ := (membership _ _ _).mp e
  have rows : ∀ q : Path, ∃ c : Path → R, q ∈ ports y →
      (∀ p ∈ ports x, label x p ≠ label y q → c p = 0) ∧
      ∑ p ∈ ports x, c p • column R x p = w q := by
    intro q
    by_cases hq : q ∈ ports y
    · obtain ⟨c,h⟩ := represent (loc q hq)
      exact ⟨c,fun _ => h⟩
    · exact ⟨0,fun h => (hq h).elim⟩
  choose c hc using rows
  refine ⟨fun p q => c q p,from_basis (fun p hp q hq => (hc q hq).1 p hp) ?_⟩
  intro s hs t ht
  rw [Finset.sum_comm]
  let j : ↥(basis x) := ⟨s,hs⟩
  have h := congrFun (flow t (subroutes _ ht)) j
  rw [Finset.sum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro q hq
  have qy : q ∈ ports y := by simpa using inside (subroutes _ ht) hq
  exact (coordinate (c q) j).symm.trans (congrFun (hc q qy).2 j)

theorem single_model : (1 : Space R x) ∈ eval (sample R x) y ↔
    ∃ C : Table R, Cert x y C :=
  ⟨recover,fun ⟨_,h⟩ => h.sound _ (source R x)⟩

def Universal (R : Type u) [Ring R] (x y : Expr) :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] (v : Nat → Submodule R M),
    eval v x ≤ eval v y

theorem exact_key : Universal R x y ↔ ∃ C : Table R, Cert x y C :=
  ⟨fun h => recover (h _ (sample R x) (source R x)),fun ⟨_,h⟩ _ _ _ v => h.sound v⟩

theorem universal_dual : Universal R x y ↔ Universal R (dual y) (dual x) := by
  have next : ∀ a b : Expr, Universal R a b → Universal R (dual b) (dual a) := by
    intro a b u
    obtain ⟨_,h⟩ := exact_key.mp u
    exact exact_key.mpr ⟨_,h.dualize⟩
  exact ⟨next _ _,fun h => by simpa using next _ _ h⟩

theorem push {S : Type*} [Ring S] (φ : R →+* S) (h : Universal R x y) :
    Universal S x y := by
  obtain ⟨_,k⟩ := exact_key.mp h
  exact exact_key.mpr ⟨_,k.change φ⟩

theorem integer_test (h : (1 : Space ℤ x) ∈ eval (sample ℤ x) y)
    (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (v : Nat → Submodule R M) :
    eval v (dual y) ≤ eval v (dual x) := by
  obtain ⟨_,k⟩ := recover h
  exact (k.dualize.change (Int.castRingHom R)).sound v

#print axioms source
#print axioms recover
#print axioms single_model
#print axioms exact_key
#print axioms universal_dual
#print axioms push
#print axioms integer_test
end ProofDynamics.LatticeProof.LinearKey
