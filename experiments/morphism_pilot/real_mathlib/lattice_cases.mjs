const pre = "import Mathlib\n\nnamespace MorphismPilot\n";
const close = "\nend MorphismPilot\n";
const cand = (id, body, features=undefined) => ({id,code:pre+body+close,...(features?{features}:{})});

function natLattice(kind) {
  const meet = kind === "inf";
  const cls = meet ? "SemilatticeInf" : "SemilatticeSup";
  const maps = [
    ["gcd","Nat.gcd"], ["lcm","Nat.lcm"], ["mul","(· * ·)"],
    ["min","min"], ["max","max"], ["first","fun a _ => a"], ["second","fun _ b => b"]
  ];
  return {
    id:"nat-divisibility-"+kind, family:"divisibility-order", split:"test",
    sourceTheorem:meet?"inf_left_comm":"sup_left_comm",
    sourceFile:"Mathlib/Order/Defs/Lattice.lean",
    candidates:maps.map(([id,expr])=>cand(id,`
def op : ℕ → ℕ → ℕ := ${expr}

def witness : ${cls} ℕ where
  le := (· ∣ ·)
  lt := fun a b => a ∣ b ∧ ¬ b ∣ a
  lt_iff_le_not_ge := by intros; rfl
  le_refl := fun a => dvd_refl a
  le_trans := fun _ _ _ h₁ h₂ => dvd_trans h₁ h₂
  le_antisymm := fun _ _ h₁ h₂ => Nat.dvd_antisymm h₁ h₂
  ${meet?"inf":"sup"} := op
  ${meet?
  "inf_le_left := by intro a b; simpa only [op] using Nat.gcd_dvd_left a b\n  inf_le_right := by intro a b; simpa only [op] using Nat.gcd_dvd_right a b\n  le_inf := by intro a b c h₁ h₂; simpa only [op] using Nat.dvd_gcd h₁ h₂":
  "le_sup_left := by intro a b; simpa only [op] using Nat.dvd_lcm_left a b\n  le_sup_right := by intro a b; simpa only [op] using Nat.dvd_lcm_right a b\n  sup_le := by intro a b c h₁ h₂; simpa only [op] using Nat.lcm_dvd h₁ h₂"}
theorem certificate (a b c : ℕ) : op a (op b c) = op b (op a c) :=
  @${meet?"inf_left_comm":"sup_left_comm"} ℕ witness a b c
`))
  };
}

const smaps = [
  ["or","fun a b => {x | x ∈ a ∨ x ∈ b}"],
  ["and","fun a b => {x | x ∈ a ∧ x ∈ b}"],
  ["xor","fun a b => {x | (x ∈ a ∧ x ∉ b) ∨ (x ∈ b ∧ x ∉ a)}"],
  ["difference","fun a b => {x | x ∈ a ∧ x ∉ b}"],
  ["first","fun a _ => a"],["second","fun _ b => b"]
];

function setLattice(kind) {
  const meet=kind==="inf";
  const cls=meet?"SemilatticeInf":"SemilatticeSup";
  return {
    id:"set-inclusion-"+kind,family:"boolean-set-order",split:"validation",
    sourceTheorem:meet?"inf_left_comm":"sup_left_comm",
    sourceFile:"Mathlib/Order/Defs/Lattice.lean",
    candidates:smaps.map(([id,expr])=>cand(id,`
def op {α : Type} : Set α → Set α → Set α := ${expr}

def witness (α : Type) : ${cls} (Set α) where
  le := fun a b => ∀ x, x ∈ a → x ∈ b
  le_refl := by intro a x h; exact h
  le_trans := by intro a b c hab hbc x hx; exact hbc x (hab x hx)
  le_antisymm := by intro a b hab hba; ext x; exact ⟨hab x, hba x⟩
  ${meet?"inf":"sup"} := op
  ${meet?
  "inf_le_left := by intro a b x hx; simp only [op, Set.mem_setOf_eq] at hx; tauto\n  inf_le_right := by intro a b x hx; simp only [op, Set.mem_setOf_eq] at hx; tauto\n  le_inf := by intro a b c hab hac x hx; have ha := hab x hx; have hb := hac x hx; simp only [op, Set.mem_setOf_eq]; tauto":
  "le_sup_left := by intro a b x hx; simp only [op, Set.mem_setOf_eq]; tauto\n  le_sup_right := by intro a b x hx; simp only [op, Set.mem_setOf_eq]; tauto\n  sup_le := by intro a b c hac hbc x hx; have ha := hac x; have hb := hbc x; simp only [op, Set.mem_setOf_eq] at hx; tauto"}
theorem certificate {α : Type} (a b c : Set α) :
    op a (op b c) = op b (op a c) :=
  @${meet?"inf_left_comm":"sup_left_comm"} (Set α) (witness α) a b c
`))
  };
}

const bmaps=[["or","fun a b => a || b"],["and","fun a b => a && b"],["xor","Bool.xor"],["first","fun a _ => a"],["second","fun _ b => b"],["implies","fun a b => (!a) || b"]];
function boolLattice(kind) {
  const meet=kind==="inf";
  const cls=meet?"SemilatticeInf":"SemilatticeSup";
  return {
    id:"bool-implication-"+kind,family:"boolean-set-order",split:"validation",
    sourceTheorem:meet?"inf_left_comm":"sup_left_comm",
    sourceFile:"Mathlib/Order/Defs/Lattice.lean",
    candidates:bmaps.map(([id,expr])=>cand(id,`
def op : Bool → Bool → Bool := ${expr}

def witness : ${cls} Bool where
  le := fun a b => a = false ∨ b = true
  lt := fun a b => (a = false ∨ b = true) ∧ ¬ (b = false ∨ a = true)
  lt_iff_le_not_ge := by intros; rfl
  le_refl := by intro a; cases a <;> decide
  le_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
  le_antisymm := by intro a b; cases a <;> cases b <;> decide
  ${meet?"inf":"sup"} := op
  ${meet?
  "inf_le_left := by intro a b; cases a <;> cases b <;> decide\n  inf_le_right := by intro a b; cases a <;> cases b <;> decide\n  le_inf := by intro a b c; cases a <;> cases b <;> cases c <;> decide":
  "le_sup_left := by intro a b; cases a <;> cases b <;> decide\n  le_sup_right := by intro a b; cases a <;> cases b <;> decide\n  sup_le := by intro a b c; cases a <;> cases b <;> cases c <;> decide"}
theorem certificate (a b c : Bool) :
    op a (op b c) = op b (op a c) :=
  @${meet?"inf_left_comm":"sup_left_comm"} Bool witness a b c
`))
  };
}

function booleanRingOnSet() {
  const pairs=[["xor","and"],["or","and"],["and","or"],["difference","and"],["xor","or"],["or","xor"]];
  return {id:"set-boolean-ring",family:"boolean-ring-boolean-algebra",split:"test",
    sourceTheorem:"BooleanRing.mul_one_add_self",
    sourceFile:"Mathlib/Algebra/Ring/BooleanRing.lean",
    candidates:pairs.map(([sum,product])=>{
      const a=smaps.find(([k])=>k===sum)[1], b=smaps.find(([k])=>k===product)[1];
      return cand(sum+"-"+product,`
noncomputable section
open Classical
def plus {α : Type} : Set α → Set α → Set α := ${a}
def times {α : Type} : Set α → Set α → Set α := ${b}

noncomputable def witness (α : Type) : BooleanRing (Set α) where
  add := plus
  mul := times
  zero := ∅
  one := Set.univ
  neg := id
  nsmul := letI : Zero (Set α) := ⟨∅⟩; letI : Add (Set α) := ⟨plus⟩; nsmulRec
  zsmul := letI : Zero (Set α) := ⟨∅⟩; letI : Add (Set α) := ⟨plus⟩; letI : Neg (Set α) := ⟨id⟩; zsmulRec
  add_assoc := by
    intro a b c
    change plus (plus a b) c = plus a (plus b c)
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  zero_add := by
    intro a
    change plus ∅ a = a
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  add_zero := by
    intro a
    change plus a ∅ = a
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  neg_add_cancel := by
    intro a
    change plus a a = ∅
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  add_comm := by
    intro a b
    change plus a b = plus b a
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  mul_assoc := by
    intro a b c
    change times (times a b) c = times a (times b c)
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  zero_mul := by
    intro a
    change times ∅ a = ∅
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  mul_zero := by
    intro a
    change times a ∅ = ∅
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  one_mul := by
    intro a
    change times Set.univ a = a
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  mul_one := by
    intro a
    change times a Set.univ = a
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  left_distrib := by
    intro a b c
    change times a (plus b c) = plus (times a b) (times a c)
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  right_distrib := by
    intro a b c
    change times (plus a b) c = plus (times a c) (times b c)
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto
  isIdempotentElem := by
    intro a
    change times a a = a
    apply Set.ext
    intro x
    simp [plus, times] <;> tauto

theorem certificate {α : Type} (a : Set α) :
    times a (plus Set.univ a) = ∅ :=
  @BooleanRing.mul_one_add_self (Set α) (witness α) a
end
`);
    })
  };
}

const cases = () => [
  boolLattice("inf"),boolLattice("sup"),
  setLattice("inf"),setLattice("sup"),
  natLattice("inf"),natLattice("sup"),
  booleanRingOnSet()
].map(c=>({...c,candidates:c.candidates.map(d=>({...d,checks:["MorphismPilot.witness","MorphismPilot.certificate"]}))}));
export {cases};

