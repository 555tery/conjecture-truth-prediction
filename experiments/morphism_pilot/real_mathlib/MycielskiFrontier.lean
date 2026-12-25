import Mathlib
set_option maxHeartbeats 8000000

namespace MycielskiFrontier

def sourceEdges : List (Fin 11 × Fin 11) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (5,4),(5,1),(6,0),(6,2),(7,1),(7,3),(8,2),(8,4),(9,3),(9,0),
   (10,5),(10,6),(10,7),(10,8),(10,9)]

def source : SimpleGraph (Fin 11) where
  Adj u v := (u,v) ∈ sourceEdges ∨ (v,u) ∈ sourceEdges
  symm := ⟨by intro u v h; exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

instance : DecidableRel source.Adj := fun u v => by
  change Decidable ((u,v) ∈ sourceEdges ∨ (v,u) ∈ sourceEdges)
  infer_instance

def target : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (u.val < 4 ↔ v.val < 4)
  symm := ⟨by intro u v h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

def original (i : Fin 5) : Fin 11 := ⟨i.val, by omega⟩
def shadow (i : Fin 5) : Fin 11 := ⟨i.val+5, by omega⟩

private theorem oddTwoColors (a b c d e z : Fin 3)
    (h0 : a ≠ z) (h1 : b ≠ z) (h2 : c ≠ z) (h3 : d ≠ z) (h4 : e ≠ z)
    (h01 : a ≠ b) (h12 : b ≠ c) (h23 : c ≠ d) (h34 : d ≠ e) (h40 : e ≠ a) : False := by
  first
  | omega
  | fin_cases z <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases d <;> fin_cases e <;> simp_all

theorem noThreeColor (f : Fin 11 → Fin 3)
    (proper : ∀ u v, source.Adj u v → f u ≠ f v) : False := by
  let apex := f 10
  let col (i : Fin 5) := if f (original i) = apex then f (shadow i) else f (original i)
  have shadow_ne (i : Fin 5) : f (shadow i) ≠ apex := by
    exact proper (shadow i) 10 (by fin_cases i <;> decide)
  have cne (i : Fin 5) : col i ≠ apex := by
    by_cases h : f (original i) = apex
    · simpa [col, h] using shadow_ne i
    · simpa [col, h] using h
  have cdiff (i j : Fin 5)
      (h1 : source.Adj (original i) (original j))
      (h2 : source.Adj (shadow i) (original j))
      (h3 : source.Adj (original i) (shadow j)) : col i ≠ col j := by
    by_cases hi : f (original i) = apex
    · by_cases hj : f (original j) = apex
      · exact False.elim ((proper _ _ h1) (hi.trans hj.symm))
      · simpa [col, hi, hj] using proper _ _ h2
    · by_cases hj : f (original j) = apex
      · simpa [col, hi, hj] using proper _ _ h3
      · simpa [col, hi, hj] using proper _ _ h1
  exact oddTwoColors (col 0) (col 1) (col 2) (col 3) (col 4) apex
    (cne 0) (cne 1) (cne 2) (cne 3) (cne 4)
    (cdiff 0 1 (by decide) (by decide) (by decide))
    (cdiff 1 2 (by decide) (by decide) (by decide))
    (cdiff 2 3 (by decide) (by decide) (by decide))
    (cdiff 3 4 (by decide) (by decide) (by decide))
    (cdiff 4 0 (by decide) (by decide) (by decide))

def color (x : Fin 11) : Fin 4 :=
  if x.val = 0 then 3
  else if x.val = 1 then 2
  else if x.val = 2 then 0
  else if x.val = 3 then 2
  else if x.val = 4 then 0
  else if x.val = 10 then 0
  else 1

theorem properColor : ∀ u v, source.Adj u v → color u ≠ color v := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

def injectFour : Fin 4 ↪ Fin 7 where
  toFun x := ⟨x.val, by omega⟩
  inj' := by
    intro x y h
    have hv : x.val = y.val := congrArg (fun z : Fin 7 => z.val) h
    exact Fin.ext hv

def mapPoint (x : Fin 11) : Fin 7 := injectFour (color x)

def witness : source →g target where
  toFun := mapPoint
  map_rel' := by
    intro u v huv
    change mapPoint u ≠ mapPoint v ∧ ((mapPoint u).val < 4 ↔ (mapPoint v).val < 4)
    refine ⟨fun e => properColor u v huv (injectFour.injective e), ?_⟩
    change (color u).val < 4 ↔ (color v).val < 4
    exact ⟨fun _ => (color v).isLt, fun _ => (color u).isLt⟩

theorem certificate (u v : Fin 11) (h : source.Reachable u v) :
    target.Reachable (mapPoint u) (mapPoint v) :=
  SimpleGraph.Reachable.map witness h

def preserves (f : Fin 11 → Fin 7) : Prop :=
  ∀ x y, source.Adj x y → target.Adj (f x) (f y)

theorem positive_extension (a : Fin 11) (q : Fin 7) (hq : q.val < 4) :
    ∃ f : Fin 11 → Fin 7, f a = q ∧ preserves f := by
  let s : Fin 4 := ⟨q.val,hq⟩
  let e : Fin 4 ≃ Fin 4 := Equiv.swap (color a) s
  let f : Fin 11 → Fin 7 := fun x => injectFour (e (color x))
  refine ⟨f, ?_, ?_⟩
  · apply Fin.ext
    change (e (color a)).val = q.val
    simp [e,s]
  · intro x y hxy
    change f x ≠ f y ∧ ((f x).val < 4 ↔ (f y).val < 4)
    refine ⟨?_, ?_⟩
    · intro h
      exact properColor x y hxy (e.injective (injectFour.injective h))
    · change (e (color x)).val < 4 ↔ (e (color y)).val < 4
      exact ⟨fun _ => (e (color y)).isLt, fun _ => (e (color x)).isLt⟩

private theorem apexComponent (f : Fin 11 → Fin 7) (h : preserves f) (x : Fin 11) :
    (f x).val < 4 ↔ (f 10).val < 4 := by
  have bridge (u v : Fin 11) (ha : source.Adj u v) :
      (f u).val < 4 ↔ (f v).val < 4 := (h u v ha).2
  fin_cases x
  · exact (bridge 0 6 (by decide)).trans (bridge 6 10 (by decide))
  · exact (bridge 1 7 (by decide)).trans (bridge 7 10 (by decide))
  · exact (bridge 2 8 (by decide)).trans (bridge 8 10 (by decide))
  · exact (bridge 3 9 (by decide)).trans (bridge 9 10 (by decide))
  · exact (bridge 4 5 (by decide)).trans (bridge 5 10 (by decide))
  · exact bridge 5 10 (by decide)
  · exact bridge 6 10 (by decide)
  · exact bridge 7 10 (by decide)
  · exact bridge 8 10 (by decide)
  · exact bridge 9 10 (by decide)
  · rfl

theorem refutes_bad_component (a : Fin 11) (q : Fin 7) (hq : 4 ≤ q.val) :
    ¬ (∃ f : Fin 11 → Fin 7, f a = q ∧ preserves f) := by
  rintro ⟨f,h0,h⟩
  have hnApex : ¬ (f 10).val < 4 := by
    intro hp
    have hbad := (apexComponent f h a).mpr hp
    rw [h0] at hbad
    omega
  have hge (x : Fin 11) : 4 ≤ (f x).val := by
    by_contra hn
    have hx : (f x).val < 4 := by omega
    exact hnApex ((apexComponent f h x).mp hx)
  let g : Fin 11 → Fin 3 := fun x => ⟨(f x).val-4, by
    have hx := hge x
    have hlt := (f x).isLt
    omega⟩
  have proper : ∀ x y, source.Adj x y → g x ≠ g y := by
    intro x y he ge
    have neq : f x ≠ f y := (h x y he).1
    apply neq
    apply Fin.ext
    have eq := congrArg Fin.val ge
    change (f x).val-4 = (f y).val-4 at eq
    have hx := hge x
    have hy := hge y
    omega
  exact noThreeColor g proper

end MycielskiFrontier

#print axioms MycielskiFrontier.certificate
#print axioms MycielskiFrontier.positive_extension
#print axioms MycielskiFrontier.refutes_bad_component
