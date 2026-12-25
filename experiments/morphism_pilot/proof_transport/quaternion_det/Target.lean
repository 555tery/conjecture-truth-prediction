import Mathlib

namespace FourSquareTarget

structure Point where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def product (x y : Point) : Point :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,
   x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,
   x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a⟩

def normSq (x : Point) : ℝ :=
  x.a^2+x.b^2+x.c^2+x.d^2

def unit : Point := ⟨1,0,0,0⟩

def NormLaw : Prop :=
  ∀ x y : Point, normSq (product x y) = normSq x * normSq y

end FourSquareTarget
