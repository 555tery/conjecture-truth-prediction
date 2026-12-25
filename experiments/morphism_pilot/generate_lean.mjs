import { solve, rack } from "./solver.mjs";

function term(word, args) {
  return word.map(i => i > 0 ? args[i - 1] : "(" + args[-i - 1] + ")⁻¹").reduce((a, b) => "(" + a + " * " + b + ")");
}

const header = `import Mathlib.Tactic.Group

namespace MorphismPilot

structure RackPresentation (A : Type*) where
  act : A → A → A
  undo : A → A → A
  left_inverse : ∀ x y, undo x (act x y) = y
  right_inverse : ∀ x y, act x (undo x y) = y
  self_distributive : ∀ x y z, act x (act y z) = act (act x y) (act x z)

theorem rackNested {A : Type*} (R : RackPresentation A) (a b c d : A) :
    R.act a (R.act b (R.act c d)) =
      R.act (R.act a b) (R.act (R.act a c) (R.act a d)) := by
  rw [R.self_distributive a b (R.act c d), R.self_distributive a c d]

section
variable {G : Type*} [Group G]
`;

function certificate(mapping, i) {
  const a = (x, y) => term(mapping.act, [x,y]);
  const left = a("a", a("b", a("c", "d")));
  const right = a(a("a","b"), a(a("a","c"), a("a","d")));
  return `
def bridge${i} : RackPresentation G where
  act := fun x y => ${a("x","y")}
  undo := fun x y => ${term(mapping.undo, ["x","y"])}
  left_inverse := by intros; group
  right_inverse := by intros; group
  self_distributive := by intros; group

theorem transported${i} (a b c d : G) :
    ${left} = ${right} :=
  rackNested (bridge${i} : RackPresentation G) a b c d

#print axioms transported${i}
`;
}
console.log(header + solve(rack).solutions.map(certificate).join("") + "\nend\nend MorphismPilot");
