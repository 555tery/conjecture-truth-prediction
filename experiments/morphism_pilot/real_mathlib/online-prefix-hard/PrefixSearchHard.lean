import Mathlib

open Lean Meta Elab Tactic

namespace PrefixSearchHard

set_option maxRecDepth 2048

abbrev Shape := Array Nat

def bump (a : Shape) (i : Nat) : Shape :=
  a.set! i (a[i]! + 1)

partial def hist (e : Expr) (a : Shape) : Shape :=
  match e with
  | .bvar _ => bump a 2
  | .fvar _ => bump a 3
  | .mvar _ => bump a 4
  | .sort _ => bump a 5
  | .const _ _ => bump a 6
  | .app f x => hist x (hist f (bump a 7))
  | .lam _ t b _ => hist b (hist t (bump a 8))
  | .forallE _ t b _ => hist b (hist t (bump a 9))
  | .letE _ t v b _ => hist b (hist v (hist t (bump a 10)))
  | .lit _ => bump a 11
  | .mdata _ b => hist b a
  | .proj _ _ b => hist b (bump a 12)

structure StateShape where
  shape : Shape
  key : String

def snapshot : TacticM StateShape := do
  let gs ← getUnsolvedGoals
  let mut a := (Array.replicate 13 0).set! 0 gs.length
  let mut keys : Array String := #[]
  for g in gs do
    let (v,k) ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      let mut localShape := hist t a
      let mut parts := #[(← ppExpr t).pretty]
      for d in ← getLCtx do
        localShape := hist (← instantiateMVars d.type) (bump localShape 1)
        parts := parts.push (← ppExpr d.type).pretty
      return (localShape, String.intercalate "|" parts.toList)
    a := v
    keys := keys.push k
  return ⟨a, String.intercalate "||" keys.toList⟩

def delta (a b : Shape) : List Int :=
  List.zipWith (fun x y => Int.ofNat y - Int.ofNat x) a.toList b.toList

def norm (v : List Int) : Nat := v.foldl (fun s x => s + x.natAbs) 0

def directionDistance (old new : List Int) : Nat :=
  let p := norm old
  let q := norm new
  if p == 0 || q == 0 then 2000 else
    1000 * norm (List.zipWith (fun x y => x * Int.ofNat q - y * Int.ofNat p) old new) / (p*q)

def size (a : Shape) : Nat := a.toList.foldl (· + ·) 0

structure Stats where
  attempts : Nat := 0
  rejected : Nat := 0
  unchanged : Nat := 0
  expanded : Nat := 0
  differingOrder : Nat := 0

structure Candidate where
  state : Lean.Elab.Tactic.SavedState
  shape : StateShape
  motion : List Int
  idx : Nat

def bank : TacticM (Array Syntax) := do
  return #[← `(tactic| intro), ← `(tactic| constructor), ← `(tactic| left),
    ← `(tactic| right), ← `(tactic| assumption), ← `(tactic| rfl),
    ← `(tactic| symm), ← `(tactic| contradiction), ← `(tactic| casesm _ ∧ _),
    ← `(tactic| casesm _ ∨ _), ← `(tactic| simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff] at *),
    ← `(tactic| simp only [mul_assoc, mul_one, one_mul] at *)]

def rank (geom : Bool) (prior : Option (List Int)) (c : Candidate) : Nat × Nat × Nat × Nat :=
  let a := c.shape.shape
  let d := if geom then (prior.map (fun p => directionDistance p c.motion)).getD 0 else 0
  (a[0]!, d, size a, c.idx)

partial def search (tactics : Array Syntax) (geom : Bool) (prior : Option (List Int))
    (stats : IO.Ref Stats) (budget depth : Nat) : TacticM Bool := do
  let before ← snapshot
  if before.shape[0]! == 0 then return true
  if depth == 0 || (← stats.get).attempts >= budget then return false
  stats.modify fun s => {s with expanded := s.expanded + 1}
  let origin ← Tactic.saveState
  let mut candidates : Array Candidate := #[]
  for i in [:tactics.size] do
    if (← stats.get).attempts >= budget then break
    origin.restore
    stats.modify fun s => {s with attempts := s.attempts + 1}
    try
      evalTactic tactics[i]!
      let after ← snapshot
      if after.key == before.key then
        stats.modify fun s => {s with unchanged := s.unchanged + 1}
      else
        candidates := candidates.push ⟨← Tactic.saveState, after, delta before.shape after.shape, i⟩
    catch _ =>
      stats.modify fun s => {s with rejected := s.rejected + 1}
  let sorted (useGeom : Bool) := candidates.toList.mergeSort fun a b =>
    let (ag,ad,az,ai) := rank useGeom prior a
    let (bg,bd,bz,bi) := rank useGeom prior b
    if ag != bg then ag < bg else if ad != bd then ad < bd else if az != bz then az < bz else ai ≤ bi
  let ordered := sorted geom
  if (sorted true).map (·.idx) != (sorted false).map (·.idx) then
    stats.modify fun s => {s with differingOrder := s.differingOrder + 1}
  for c in ordered do
    c.state.restore
    if ← search tactics geom (some c.motion) stats budget (depth-1) then return true
  origin.restore
  return false

def certify (g : MVarId) : TacticM Unit := g.withContext do
  let xs := (← getLCtx).getFVars
  let p ← instantiateMVars (mkMVar g)
  let t ← instantiateMVars (← g.getType)
  let proof ← instantiateMVars (← mkLambdaFVars xs p)
  let typ ← instantiateMVars (← mkForallFVars xs t)
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars || proof.hasSorry ||
     typ.hasMVar || typ.hasFVar || typ.hasLooseBVars || typ.hasSorry then
    throwError "invalid open search certificate"
  let levels := (Lean.collectLevelParams (Lean.collectLevelParams {} typ) proof).params.toList
  let decl : Declaration := .thmDecl {name := `PrefixSearchHard.certificate, levelParams := levels, type := typ, value := proof}
  match (← getEnv).toKernelEnv.addDeclCore 0 4096 decl none with
  | .ok _ => pure ()
  | .error _ => throwError "kernel rejected search certificate"

elab "compare_prefix_search_hard " id:str : tactic => do
  let root ← getMainGoal
  let origin ← Tactic.saveState
  let tactics ← bank
  for budget in [104, 260] do
    let order := if (id.getString.length + budget / 104) % 2 == 0 then [true,false] else [false,true]
    for geom in order do
      origin.restore
      let stats ← IO.mkRef ({} : Stats)
      let h ← IO.getNumHeartbeats
      let t ← IO.monoMsNow
      let solved ← search tactics geom none stats budget 16
      if solved then certify root
      let elapsed ← IO.monoMsNow
      let hearts ← IO.getNumHeartbeats
      let s ← stats.get
      IO.println s!"HARD_PREFIX_RESULT {id.getString} {budget} {geom} {solved} {s.attempts} {s.rejected} {s.unchanged} {s.expanded} {s.differingOrder} {hearts-h} {elapsed-t}"
  origin.restore

end PrefixSearchHard

set_option maxHeartbeats 0

example (A B C D : Prop) : A ∧ (B ∧ (C ∧ D)) → D ∧ (B ∧ A) := by
  compare_prefix_search_hard "nested_conj"
  tauto
example (A B C : Prop) : (A ∨ B) ∧ C → (C ∧ B) ∨ (C ∧ A) := by
  compare_prefix_search_hard "nested_disj"
  tauto
example (A B C D : Prop) : (A ∧ B) ∨ (C ∧ D) → (B ∨ D) ∧ (A ∨ C) := by
  compare_prefix_search_hard "disj_conj"
  tauto
example (A B C : Prop) : (A ∧ B) ∨ C → (B ∨ C) ∧ (A ∨ C) := by
  compare_prefix_search_hard "nested_cases"
  tauto
example (A B C : Prop) : A → B → C → (B ∧ C) ∧ (A ∨ B) := by
  compare_prefix_search_hard "nested_intro"
  tauto
example (A B : Prop) : A ∧ (B ∨ A) → (A ∧ B) ∨ (A ∧ A) := by
  compare_prefix_search_hard "dup_case"
  tauto
example (s t u : Set Nat) : (s ∩ t) ∩ u ⊆ (u ∩ s) ∪ t := by
  compare_prefix_search_hard "set_reorder"
  intro x hx
  exact Or.inl ⟨hx.2,hx.1.1⟩
example (s t u : Set Nat) : (s ∪ t) ∩ u ⊆ (u ∩ t) ∪ (u ∩ s) := by
  compare_prefix_search_hard "set_case"
  intro x hx
  rcases hx.1 with h | h
  · exact Or.inr ⟨hx.2,h⟩
  · exact Or.inl ⟨hx.2,h⟩
example (s t u : Set Nat) : s ∩ (t ∪ u) ⊆ (s ∩ u) ∪ (s ∩ t) := by
  compare_prefix_search_hard "set_distribution"
  intro x hx
  rcases hx.2 with h | h
  · exact Or.inr ⟨hx.1,h⟩
  · exact Or.inl ⟨hx.1,h⟩
example {G : Type} [Group G] (a b : G) : a = b → (a * 1 = b) ∧ (1 * b = a) := by
  compare_prefix_search_hard "group_eq"
  intro h
  simp [h]
example {G : Type} [Group G] (a b c : G) :
    a = b → b = c → (a * 1 = b) ∧ (1 * c = b) := by
  compare_prefix_search_hard "group_chain"
  intro h₁ h₂
  constructor
  · simpa using h₁
  · simpa using h₂.symm
example {G : Type} [Group G] (a b c : G) :
    ((a*b)*c)*1 = a*(b*c) ∧ 1*(a*b) = a*b := by
  compare_prefix_search_hard "group_assoc"
  simp [mul_assoc]
