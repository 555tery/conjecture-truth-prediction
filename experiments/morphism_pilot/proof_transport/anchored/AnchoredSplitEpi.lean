import Mathlib

namespace AnchoredSplitEpi

theorem transferIdem {A B : Type} (a : A → A) (b : B → B)
    (p : A → B) (i : B → A)
    (hA : ∀ x, a (a x) = a x)
    (hs : ∀ y, p (i y) = y)
    (ha : ∀ x, p (a x) = b (p x)) :
    ∀ y, b (b y) = b y := by
  intro y
  calc
    b (b y) = p (a (a (i y))) := by simp only [ha, hs]
    _ = p (a (i y)) := congrArg p (hA (i y))
    _ = b y := by simp only [ha, hs]

theorem transferInvol {A B : Type} (a : A → A) (b : B → B)
    (p : A → B) (i : B → A)
    (hA : ∀ x, a (a x) = x)
    (hs : ∀ y, p (i y) = y)
    (ha : ∀ x, p (a x) = b (p x)) :
    ∀ y, b (b y) = y := by
  intro y
  calc
    b (b y) = p (a (a (i y))) := by simp only [ha, hs]
    _ = p (i y) := congrArg p (hA (i y))
    _ = y := hs y

theorem transferComm {A B : Type} (a c : A → A) (b d : B → B)
    (p : A → B) (i : B → A)
    (hA : ∀ x, a (c x) = c (a x))
    (hs : ∀ y, p (i y) = y)
    (ha : ∀ x, p (a x) = b (p x))
    (hc : ∀ x, p (c x) = d (p x)) :
    ∀ y, b (d y) = d (b y) := by
  intro y
  calc
    b (d y) = p (a (c (i y))) := by simp only [ha, hc, hs]
    _ = p (c (a (i y))) := congrArg p (hA (i y))
    _ = d (b y) := by simp only [ha, hc, hs]

theorem transferRegular {A B : Type} (a c : A → A) (b d : B → B)
    (p : A → B) (i : B → A)
    (hA : ∀ x, a (c (a x)) = a x)
    (hs : ∀ y, p (i y) = y)
    (ha : ∀ x, p (a x) = b (p x))
    (hc : ∀ x, p (c x) = d (p x)) :
    ∀ y, b (d (b y)) = b y := by
  intro y
  calc
    b (d (b y)) = p (a (c (a (i y)))) := by simp only [ha, hc, hs]
    _ = p (a (i y)) := congrArg p (hA (i y))
    _ = b y := by simp only [ha, hs]

#print axioms transferIdem
#print axioms transferInvol
#print axioms transferComm
#print axioms transferRegular

end AnchoredSplitEpi
