import Mathlib
open Set OrderDual
open Lean Meta Elab Tactic
set_option maxHeartbeats 1000000
universe u v
namespace KeyDualProbe

private partial def keyNodes : Expr → Nat
  | .app a b => 1 + keyNodes a + keyNodes b
  | .lam _ a b _ => 1 + keyNodes a + keyNodes b
  | .forallE _ a b _ => 1 + keyNodes a + keyNodes b
  | .letE _ a b c _ => 1 + keyNodes a + keyNodes b + keyNodes c
  | .mdata _ b => 1 + keyNodes b
  | .proj _ _ b => 1 + keyNodes b
  | _ => 1
private def keyStateVector : TacticM (Array Nat) := do
  let mut propN : Nat := 0
  let mut dataN : Nat := 0
  let mut targetNodes : Nat := 0
  let mut constCount : Nat := 0
  let mut localCount : Nat := 0
  let mut localTypeNodes : Nat := 0
  let mut targetsWithMVar : Nat := 0
  let mut targetsWithFVar : Nat := 0
  for g in ← getUnsolvedGoals do
    let (p, n, c, l, lt, m, f) ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      let p ← isProp t
      let mut l : Nat := 0
      let mut lt : Nat := 0
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          l := l + 1
          lt := lt + keyNodes (← instantiateMVars d.type)
      pure (p, keyNodes t, t.getUsedConstants.size, l, lt, t.hasMVar, t.hasFVar)
    propN := propN + if p then 1 else 0
    dataN := dataN + if p then 0 else 1
    targetNodes := targetNodes + n
    constCount := constCount + c
    localCount := localCount + l
    localTypeNodes := localTypeNodes + lt
    targetsWithMVar := targetsWithMVar + if m then 1 else 0
    targetsWithFVar := targetsWithFVar + if f then 1 else 0
  return #[propN, dataN, targetNodes, constCount, localCount, localTypeNodes, targetsWithMVar, targetsWithFVar]
elab "key_step" p:str s:str n:num "(" t:tacticSeq ")" : tactic => do
  let before ← keyStateVector
  evalTactic t
  let after ← keyStateVector
  logInfo m!"KEY_STEP {Json.compress (Json.mkObj [("pair", toJson p.getString), ("side", toJson s.getString), ("step", toJson n.getNat), ("before", toJson before), ("after", toJson after)])}"

theorem sourceMono {α : Type u} {β : Type v} [SemilatticeSup α] [SemilatticeSup β]
    {f : α → β} (h : Monotone f) (x y : α) : f x ⊔ f y ≤ f (x ⊔ y) := by
  key_step "mono" "source" 0 (apply @sup_le β)
  · guard_target = f x ≤ f (x ⊔ y)
    exact h le_sup_left
  · guard_target = f y ≤ f (x ⊔ y)
    exact h le_sup_right

theorem targetMono {α : Type u} {β : Type v} [SemilatticeInf α] [SemilatticeInf β]
    {f : α → β} (h : Monotone f) (x y : α) : f (x ⊓ y) ≤ f x ⊓ f y := by
  fail_if_success (apply @sup_le β)
  key_step "mono" "target" 0 (refine @sup_le (OrderDual β) (OrderDual.instSemilatticeSup β) (f x) (f y) (f (x ⊓ y)) ?_ ?_)
  · change f (x ⊓ y) ≤ f x
    guard_target = f (x ⊓ y) ≤ f x
    exact h (show x ⊓ y ≤ x from @le_sup_left (OrderDual α) (OrderDual.instSemilatticeSup α) x y)
  · change f (x ⊓ y) ≤ f y
    guard_target = f (x ⊓ y) ≤ f y
    exact h (show x ⊓ y ≤ y from @le_sup_right (OrderDual α) (OrderDual.instSemilatticeSup α) x y)


theorem sourceCongrLeft {α : Type u} [SemilatticeSup α] {a b c : α}
    (hb : b ≤ a ⊔ c) (hc : c ≤ a ⊔ b) : a ⊔ b = a ⊔ c := by
  key_step "congr_left" "source" 0 (apply @le_antisymm α)
  · key_step "congr_left" "source" 1 (apply @sup_le α)
    · exact le_sup_left
    · exact hb
  · key_step "congr_left" "source" 2 (apply @sup_le α)
    · exact le_sup_left
    · exact hc

theorem targetCongrLeft {α : Type u} [SemilatticeInf α] {a b c : α}
    (hb : a ⊓ c ≤ b) (hc : a ⊓ b ≤ c) : a ⊓ b = a ⊓ c := by
  key_step "congr_left" "target" 0 (refine @le_antisymm (OrderDual α) (OrderDual.instPartialOrder α) (a ⊓ b : α) (a ⊓ c : α) ?_ ?_)
  · change a ⊓ c ≤ a ⊓ b
    guard_target = a ⊓ c ≤ a ⊓ b
    key_step "congr_left" "target" 1 (refine @sup_le (OrderDual α) (OrderDual.instSemilatticeSup α) a b (a ⊓ c : α) ?_ ?_)
    · exact @le_sup_left (OrderDual α) (OrderDual.instSemilatticeSup α) a c
    · exact hb
  · change a ⊓ b ≤ a ⊓ c
    guard_target = a ⊓ b ≤ a ⊓ c
    key_step "congr_left" "target" 2 (refine @sup_le (OrderDual α) (OrderDual.instSemilatticeSup α) a c (a ⊓ b : α) ?_ ?_)
    · exact @le_sup_left (OrderDual α) (OrderDual.instSemilatticeSup α) a b
    · exact hc


theorem sourceCongrRight {α : Type u} [SemilatticeSup α] {a b c : α}
    (ha : a ≤ b ⊔ c) (hb : b ≤ a ⊔ c) : a ⊔ c = b ⊔ c := by
  key_step "congr_right" "source" 0 (apply @le_antisymm α)
  · key_step "congr_right" "source" 1 (apply @sup_le α)
    · exact ha
    · exact le_sup_right
  · key_step "congr_right" "source" 2 (apply @sup_le α)
    · exact hb
    · exact le_sup_right

theorem targetCongrRight {α : Type u} [SemilatticeInf α] {a b c : α}
    (ha : b ⊓ c ≤ a) (hb : a ⊓ c ≤ b) : a ⊓ c = b ⊓ c := by
  key_step "congr_right" "target" 0 (refine @le_antisymm (OrderDual α) (OrderDual.instPartialOrder α) (a ⊓ c : α) (b ⊓ c : α) ?_ ?_)
  · change b ⊓ c ≤ a ⊓ c
    guard_target = b ⊓ c ≤ a ⊓ c
    key_step "congr_right" "target" 1 (refine @sup_le (OrderDual α) (OrderDual.instSemilatticeSup α) a c (b ⊓ c : α) ?_ ?_)
    · exact ha
    · exact @le_sup_right (OrderDual α) (OrderDual.instSemilatticeSup α) b c
  · change a ⊓ c ≤ b ⊓ c
    guard_target = a ⊓ c ≤ b ⊓ c
    key_step "congr_right" "target" 2 (refine @sup_le (OrderDual α) (OrderDual.instSemilatticeSup α) b c (a ⊓ c : α) ?_ ?_)
    · exact hb
    · exact @le_sup_right (OrderDual α) (OrderDual.instSemilatticeSup α) a c


theorem sourceBound {α : Type u} [Preorder α] (a : α) : BddAbove (Iio a) := by
  key_step "bound" "source" 0 (refine ⟨a, ?_⟩)
  intro x hx
  guard_target = x ≤ a
  key_step "bound" "source" 1 (apply @le_of_lt α)
  exact hx

theorem targetBound {α : Type u} [Preorder α] (a : α) : BddBelow (Ioi a) := by
  key_step "bound" "target" 0 (refine ⟨a, ?_⟩)
  intro x hx
  guard_target = a ≤ x
  key_step "bound" "target" 1 (refine @le_of_lt (OrderDual α) (inferInstance : Preorder (OrderDual α)) x a ?_)
  exact hx


#check @Monotone.le_map_sup
#check @Monotone.map_inf_le
#check @sup_congr_left
#check @inf_congr_left
#check @sup_congr_right
#check @inf_congr_right
#check @bddAbove_Iio
#check @bddBelow_Ioi
#print axioms targetMono
#print axioms targetCongrLeft
#print axioms targetCongrRight
#print axioms targetBound
end KeyDualProbe
