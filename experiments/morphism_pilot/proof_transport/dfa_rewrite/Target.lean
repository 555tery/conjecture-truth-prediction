import Mathlib

namespace RewriteTarget

abbrev Vertex := Fin 7
abbrev Label := Fin 5

def table : List (Vertex × Label × Vertex) :=
  [(0,0,5),(0,1,2),(0,2,0),(0,3,5),(0,4,5),
   (1,0,1),(1,1,5),(1,2,6),(1,3,3),(1,4,1),
   (2,0,1),(2,1,4),(2,2,2),(2,3,0),(2,4,1),
   (3,0,2),(3,1,3),(3,2,1),(3,3,4),(3,4,2),
   (4,0,4),(4,1,6),(4,2,3),(4,3,6),(4,4,4),
   (5,0,3),(5,1,0),(5,2,4),(5,3,1),(5,4,3),
   (6,0,0),(6,1,1),(6,2,5),(6,3,2),(6,4,0)]

def Edge (s : Vertex) (a : Label) (t : Vertex) : Prop :=
  (s, a, t) ∈ table

instance (s : Vertex) (a : Label) (t : Vertex) : Decidable (Edge s a t) := by
  unfold Edge
  infer_instance

inductive Trace : Vertex → List Label → Vertex → Prop where
  | nil (s : Vertex) : Trace s [] s
  | cons {s q t : Vertex} {a : Label} {w : List Label} :
      Edge s a q → Trace q w t → Trace s (a :: w) t

def copies (b : List Label) : Nat → List Label
  | 0 => []
  | n+1 => b ++ copies b n

theorem Trace.comp {s q t : Vertex} {a b : List Label}
    (h₁ : Trace s a q) (h₂ : Trace q b t) :
    Trace s (a ++ b) t := by
  induction h₁ with
  | nil => exact h₂
  | cons he ht ih =>
    first
    | exact Trace.cons he ih
    | exact Trace.cons he (ih h₂)

theorem Trace.repeat {q : Vertex} {b : List Label}
    (h : Trace q b q) (n : Nat) : Trace q (copies b n) q := by
  induction n with
  | zero => exact Trace.nil q
  | succ n ih => exact Trace.comp h ih

theorem sampleTrace : Trace 0 [1, 2, 3, 4, 0, 1, 3, 2] 3 := by
  refine Trace.cons (q := 2) (by decide) ?_
  refine Trace.cons (q := 2) (by decide) ?_
  refine Trace.cons (q := 0) (by decide) ?_
  refine Trace.cons (q := 5) (by decide) ?_
  refine Trace.cons (q := 3) (by decide) ?_
  refine Trace.cons (q := 3) (by decide) ?_
  refine Trace.cons (q := 4) (by decide) ?_
  refine Trace.cons (q := 3) (by decide) ?_
  exact Trace.nil 3

def SplitStatement : Prop :=
  ∀ (s t : Vertex) (w : List Label), Trace s w t → 7 ≤ w.length →
    ∃ (q : Vertex) (a b c : List Label),
      w = a ++ b ++ c ∧ a.length + b.length ≤ 7 ∧ b ≠ [] ∧
        Trace s a q ∧ Trace q b q ∧ Trace q c t

def PumpStatement : Prop :=
  ∀ (s t : Vertex) (w : List Label), Trace s w t → 7 ≤ w.length →
    ∃ (a b c : List Label),
      w = a ++ b ++ c ∧ a.length + b.length ≤ 7 ∧ b ≠ [] ∧
        ∀ n : Nat, Trace s (a ++ (copies b n ++ c)) t

end RewriteTarget
