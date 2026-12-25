import Mathlib

open Lean Meta Elab Tactic

namespace PrefixSearch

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

structure Candidate where
  state : Lean.Elab.Tactic.SavedState
  shape : StateShape
  motion : List Int
  idx : Nat

def bank : TacticM (Array Syntax) := do
  return #[← `(tactic| intro), ← `(tactic| constructor), ← `(tactic| left),
    ← `(tactic| right), ← `(tactic| assumption), ← `(tactic| rfl),
    ← `(tactic| symm), ← `(tactic| contradiction), ← `(tactic| simp_all),
    ← `(tactic| omega), ← `(tactic| tauto)]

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
  let ordered := candidates.toList.mergeSort fun a b =>
    let (ag,ad,az,ai) := rank geom prior a
    let (bg,bd,bz,bi) := rank geom prior b
    if ag != bg then ag < bg else if ad != bd then ad < bd else if az != bz then az < bz else ai ≤ bi
  for c in ordered do
    c.state.restore
    if ← search tactics geom (some c.motion) stats budget (depth-1) then return true
  origin.restore
  return false

elab "compare_prefix_search " id:str : tactic => do
  let origin ← Tactic.saveState
  let tactics ← bank
  for budget in [44, 110, 220] do
    for geom in [false,true] do
      origin.restore
      let stats ← IO.mkRef ({} : Stats)
      let h ← IO.getNumHeartbeats
      let t ← IO.monoMsNow
      let solved ← search tactics geom none stats budget 12
      let elapsed ← IO.monoMsNow
      let hearts ← IO.getNumHeartbeats
      let s ← stats.get
      IO.println s!"PREFIX_RESULT {id.getString} {budget} {geom} {solved} {s.attempts} {s.rejected} {s.unchanged} {s.expanded} {hearts-h} {elapsed-t}"
  origin.restore

end PrefixSearch

set_option maxHeartbeats 0

example (A B C : Prop) : A ∧ (B ∧ C) → (C ∧ A) ∧ B := by
  compare_prefix_search "logic_rearrange"
  tauto

example (A B C : Prop) : (A ∨ B) ∧ C → (A ∧ C) ∨ (B ∧ C) := by
  compare_prefix_search "logic_distrib"
  tauto

example (s t : Set Nat) : s ∩ t ⊆ t ∪ s := by
  compare_prefix_search "set_inc"
  intro x hx
  exact Or.inl hx.2

example (s t u : Set Nat) : s ∩ (t ∩ u) ⊆ u ∩ (s ∪ t) := by
  compare_prefix_search "set_nested"
  intro x hx
  exact ⟨hx.2.2, Or.inl hx.1⟩

example (s t : Set Nat) : s ⊆ t → s ∩ t = s := by
  compare_prefix_search "set_absorb"
  intro h
  exact Set.inter_eq_left.mpr h

example (a b c : Nat) : a ≤ b → b ≤ c → a + 1 ≤ c + 1 := by
  compare_prefix_search "nat_order"
  omega

example (a b : Nat) : a ≤ b → a + a ≤ b + b := by
  compare_prefix_search "nat_double"
  omega

example (a b : Nat) : (a,b).2 = b ∧ (a,b).1 = a := by
  compare_prefix_search "prod_pair"
  exact ⟨rfl,rfl⟩

example (a b : Nat) : a = b → b = a ∧ a + 1 = b + 1 := by
  compare_prefix_search "nat_eq_pair"
  intro h
  cases h
  exact ⟨rfl,rfl⟩

example (a b : Int) : a < b → a ≤ b ∧ a + 1 ≤ b := by
  compare_prefix_search "int_order"
  omega

example (a b : Nat) : a = b → (a,b) = (b,a) := by
  compare_prefix_search "prod_swap"
  intro h
  cases h
  rfl

example (a b c : Nat) : a ≤ b → b ≤ c → (a ≤ c ∧ b + 2 ≤ c + 2) := by
  compare_prefix_search "nat_multi"
  omega
