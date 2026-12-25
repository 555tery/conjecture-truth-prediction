
open Lean Meta Elab Tactic
namespace LazyPreactionTraining
set_option maxRecDepth 2048
set_option maxHeartbeats 0

def tryAction (action : Syntax) : TacticM Bool := do
  try
    evalTactic action
    return true
  catch _ =>
    return false

elab "collect_preaction " id:str : tactic => do
  let orig ← Tactic.saveState
  let fs ← LazyPreaction.features
  let actions ← LazyPreaction.bank
  for i in [:actions.size] do
    orig.restore
    let h ← IO.getNumHeartbeats
    let applicable ← tryAction actions[i]!
    let closed := applicable && (← getUnsolvedGoals).isEmpty
    let mut twoStep := false
    let mut nContinuation := 0
    if applicable && !closed then
      let child ← Tactic.saveState
      for j in [:actions.size] do
        child.restore
        nContinuation := nContinuation + 1
        let ok ← tryAction actions[j]!
        if ok && (← getUnsolvedGoals).isEmpty then
          twoStep := true
    let cost := (← IO.getNumHeartbeats) - h
    IO.println s!"PREACTION_TRAIN {id.getString} {i} {String.intercalate "," (fs.toList.map toString)} {applicable} {closed} {twoStep} {nContinuation} {cost}"
  orig.restore
end LazyPreactionTraining

set_option maxHeartbeats 0

example (a b : Nat) : a = b → b = a := by
  collect_preaction "nat_sym/root"
  intro h
  collect_preaction "nat_sym/after_intro"
  exact h.symm

example (a b c : Nat) : a = b → b = c → a = c := by
  collect_preaction "nat_trans/root"
  intro h₁
  collect_preaction "nat_trans/intro1"
  intro h₂
  collect_preaction "nat_trans/intro2"
  exact h₁.trans h₂

example (a b : Nat) : a ≤ b → a ≤ b ∧ b ≥ a := by
  collect_preaction "nat_order/root"
  intro h
  collect_preaction "nat_order/intro"
  constructor
  · collect_preaction "nat_order/conj1"
    exact h
  · collect_preaction "nat_order/conj2"
    exact h

example (a : Nat) : a ≤ a := by
  collect_preaction "nat_refl/root"
  exact le_rfl

example {α β : Type} (f : α → β) (x : α) : f x = f x := by
  collect_preaction "function_refl/root"
  rfl

example {α β : Type} (f g : α → β) (x : α) : f = g → f x = g x := by
  collect_preaction "function_congr/root"
  intro h
  collect_preaction "function_congr/intro"
  cases h
  collect_preaction "function_congr/cases"
  rfl

example {α : Type} (a : α) (l : List α) : a ∈ l → a ∈ a :: l := by
  collect_preaction "list_cons/root"
  intro h
  collect_preaction "list_cons/intro"
  simp

example {α : Type} (l : List α) : l ++ [] = l := by
  collect_preaction "list_append/root"
  simp

example {α : Type} (a : α) : a ∈ [a] := by
  collect_preaction "list_single/root"
  simp

example {α : Type} (x y : Option α) : x = y → y = x := by
  collect_preaction "option_sym/root"
  intro h
  collect_preaction "option_sym/intro"
  exact h.symm

example {α : Type} (x : Option α) : x = none → x.isNone = true := by
  collect_preaction "option_none/root"
  intro h
  collect_preaction "option_none/intro"
  simp [h]

example {α : Type} (a b : α) : a = b → a ≠ b → False := by
  collect_preaction "eq_false/root"
  intro h
  collect_preaction "eq_false/intro1"
  intro h'
  collect_preaction "eq_false/intro2"
  exact h' h

example (n : Nat) : n = 0 ∨ n ≠ 0 := by
  collect_preaction "nat_dec/root"
  exact em _

example (a b : Nat) : (a ≤ b ∨ b ≤ a) → (b ≤ a ∨ a ≤ b) := by
  collect_preaction "nat_total/root"
  intro h
  collect_preaction "nat_total/intro"
  rcases h with h | h
  · collect_preaction "nat_total/case1"
    exact Or.inr h
  · collect_preaction "nat_total/case2"
    exact Or.inl h

example (a b c : Nat) : (a ≤ b ∧ b ≤ c) → a ≤ c := by
  collect_preaction "nat_chain/root"
  intro h
  collect_preaction "nat_chain/intro"
  rcases h with ⟨hab,hbc⟩
  collect_preaction "nat_chain/cases"
  exact hab.trans hbc

example (n : Nat) : n + 0 = n := by
  collect_preaction "nat_add_zero/root"
  simp
