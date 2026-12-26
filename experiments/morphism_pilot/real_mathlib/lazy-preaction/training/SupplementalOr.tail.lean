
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


def candidateFeatures : TacticM (Array Int) := do
  let fs ← LazyPreaction.features
  let gs ← getUnsolvedGoals
  if gs.isEmpty then return fs ++ #[0,0]
  gs.head!.withContext do
    let t ← instantiateMVars (← gs.head!.getType)
    if LazyPreaction.headName t != `Or then return fs ++ #[0,0]
    let args := t.getAppArgs
    let l := args[0]!
    let r := args[1]!
    let mut hasL := false
    let mut hasR := false
    for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      hasL := hasL || ty == l
      hasR := hasR || ty == r
    return fs ++ #[if hasL then 1 else 0, if hasR then 1 else 0]

elab "collect_preaction " id:str : tactic => do
  let orig ← Tactic.saveState
  let fs ← candidateFeatures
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


open Lean Meta Elab Tactic
elab "decl_type% " n:ident : term => do
  inferType (← mkConstWithFreshMVarLevels n.getId)

elab "collect_intro_path " id:str : tactic => do
  let orig ← Tactic.saveState
  for k in [:12] do
    let lit := Syntax.mkStrLit (id.getString ++ "/intro" ++ toString k)
    evalTactic (← `(tactic| collect_preaction $lit:str))
    let node ← Tactic.saveState
    let actionBank ← LazyPreaction.bank
    let fs ← LazyPreactionTraining.candidateFeatures
    for j in [1,2,3,8,9] do
      node.restore
      let ok ← LazyPreactionTraining.tryAction actionBank[j]!
      if ok && !(← getUnsolvedGoals).isEmpty then
        let childFs ← LazyPreactionTraining.candidateFeatures
        if childFs != fs then
          let childLit := Syntax.mkStrLit (id.getString ++ "/intro" ++ toString k ++ "/child" ++ toString j)
          evalTactic (← `(tactic| collect_preaction $childLit:str))
    node.restore
    let gs ← getUnsolvedGoals
    if gs.isEmpty then break
    let t ← gs.head!.withContext do whnf (← gs.head!.getType)
    if !LazyPreaction.isForallExpr t then break
    evalTactic (← `(tactic| intro))
  orig.restore

example : decl_type% Nat.add_assoc := by
  collect_intro_path "nat_0/Nat.add_assoc"
  exact Nat.add_assoc

example : decl_type% Nat.add_comm := by
  collect_intro_path "nat_1/Nat.add_comm"
  exact Nat.add_comm

example : decl_type% Nat.add_left_comm := by
  collect_intro_path "nat_2/Nat.add_left_comm"
  exact Nat.add_left_comm

example : decl_type% Nat.zero_add := by
  collect_intro_path "nat_3/Nat.zero_add"
  exact Nat.zero_add

example : decl_type% Nat.mul_comm := by
  collect_intro_path "nat_4/Nat.mul_comm"
  exact Nat.mul_comm

example : decl_type% Nat.mul_assoc := by
  collect_intro_path "nat_5/Nat.mul_assoc"
  exact Nat.mul_assoc

example : decl_type% Nat.mul_one := by
  collect_intro_path "nat_6/Nat.mul_one"
  exact Nat.mul_one

example : decl_type% Nat.one_mul := by
  collect_intro_path "nat_7/Nat.one_mul"
  exact Nat.one_mul

example : decl_type% Nat.le_trans := by
  collect_intro_path "nat_8/Nat.le_trans"
  exact Nat.le_trans

example : decl_type% Nat.succ.inj := by
  collect_intro_path "nat_9/Nat.succ.inj"
  exact Nat.succ.inj

example : decl_type% Nat.succ_ne_zero := by
  collect_intro_path "nat_10/Nat.succ_ne_zero"
  exact Nat.succ_ne_zero

example : decl_type% Nat.zero_ne_one := by
  collect_intro_path "nat_11/Nat.zero_ne_one"
  exact Nat.zero_ne_one

example : decl_type% Nat.add_le_add_left := by
  collect_intro_path "nat_12/Nat.add_le_add_left"
  exact Nat.add_le_add_left

example : decl_type% Int.add_assoc := by
  collect_intro_path "int_0/Int.add_assoc"
  exact Int.add_assoc

example : decl_type% Int.add_comm := by
  collect_intro_path "int_1/Int.add_comm"
  exact Int.add_comm

example : decl_type% Int.add_zero := by
  collect_intro_path "int_2/Int.add_zero"
  exact Int.add_zero

example : decl_type% Int.zero_add := by
  collect_intro_path "int_3/Int.zero_add"
  exact Int.zero_add

example : decl_type% Int.mul_comm := by
  collect_intro_path "int_4/Int.mul_comm"
  exact Int.mul_comm

example : decl_type% Int.mul_assoc := by
  collect_intro_path "int_5/Int.mul_assoc"
  exact Int.mul_assoc

example : decl_type% Int.mul_one := by
  collect_intro_path "int_6/Int.mul_one"
  exact Int.mul_one

example : decl_type% Int.one_mul := by
  collect_intro_path "int_7/Int.one_mul"
  exact Int.one_mul

example : decl_type% Int.neg_neg := by
  collect_intro_path "int_8/Int.neg_neg"
  exact Int.neg_neg

example : decl_type% Int.le_refl := by
  collect_intro_path "int_9/Int.le_refl"
  exact Int.le_refl

example : decl_type% Int.le_trans := by
  collect_intro_path "int_10/Int.le_trans"
  exact Int.le_trans

example : decl_type% Int.ofNat_inj := by
  collect_intro_path "int_11/Int.ofNat_inj"
  exact Int.ofNat_inj

example : decl_type% List.nil_append := by
  collect_intro_path "list_0/List.nil_append"
  exact List.nil_append

example : decl_type% List.append_nil := by
  collect_intro_path "list_1/List.append_nil"
  exact List.append_nil

example : decl_type% List.append_assoc := by
  collect_intro_path "list_2/List.append_assoc"
  exact List.append_assoc

example : decl_type% List.length_append := by
  collect_intro_path "list_3/List.length_append"
  exact List.length_append

example : decl_type% List.length_map := by
  collect_intro_path "list_4/List.length_map"
  exact List.length_map

example : decl_type% List.map_id := by
  collect_intro_path "list_5/List.map_id"
  exact List.map_id

example : decl_type% List.map_map := by
  collect_intro_path "list_6/List.map_map"
  exact List.map_map

example : decl_type% List.reverse_reverse := by
  collect_intro_path "list_7/List.reverse_reverse"
  exact List.reverse_reverse

example : decl_type% List.reverse_append := by
  collect_intro_path "list_8/List.reverse_append"
  exact List.reverse_append

example : decl_type% List.mem_append := by
  collect_intro_path "list_9/List.mem_append"
  exact List.mem_append

example : decl_type% List.mem_cons := by
  collect_intro_path "list_10/List.mem_cons"
  exact List.mem_cons

example : decl_type% List.cons.inj := by
  collect_intro_path "list_11/List.cons.inj"
  exact List.cons.inj

example : decl_type% Option.some.inj := by
  collect_intro_path "option_0/Option.some.inj"
  exact Option.some.inj

example : decl_type% Option.some_ne_none := by
  collect_intro_path "option_1/Option.some_ne_none"
  exact Option.some_ne_none


example : decl_type% Option.map_none := by
  collect_intro_path "option_3/Option.map_none"
  exact Option.map_none

example : decl_type% Option.map_some := by
  collect_intro_path "option_4/Option.map_some"
  exact Option.map_some

example : decl_type% Option.map_id := by
  collect_intro_path "option_5/Option.map_id"
  exact Option.map_id

example : decl_type% Option.map_map := by
  collect_intro_path "option_6/Option.map_map"
  exact Option.map_map

example : decl_type% Function.comp_assoc := by
  collect_intro_path "function_0/Function.comp_assoc"
  exact Function.comp_assoc

example : decl_type% Function.id_comp := by
  collect_intro_path "function_1/Function.id_comp"
  exact Function.id_comp

example : decl_type% Function.comp_id := by
  collect_intro_path "function_2/Function.comp_id"
  exact Function.comp_id

example : decl_type% Function.LeftInverse.injective := by
  collect_intro_path "function_3/Function.LeftInverse.injective"
  exact Function.LeftInverse.injective

example : decl_type% Function.RightInverse.surjective := by
  collect_intro_path "function_4/Function.RightInverse.surjective"
  exact Function.RightInverse.surjective

example : decl_type% Function.Injective.comp := by
  collect_intro_path "function_5/Function.Injective.comp"
  exact Function.Injective.comp

example : decl_type% Function.Surjective.comp := by
  collect_intro_path "function_6/Function.Surjective.comp"
  exact Function.Surjective.comp

example : decl_type% Sum.inl.inj := by
  collect_intro_path "sum_0/Sum.inl.inj"
  exact Sum.inl.inj

example : decl_type% Sum.inr.inj := by
  collect_intro_path "sum_1/Sum.inr.inj"
  exact Sum.inr.inj

example : decl_type% Sum.inl_ne_inr := by
  collect_intro_path "sum_2/Sum.inl_ne_inr"
  exact Sum.inl_ne_inr

example : decl_type% Sum.inr_ne_inl := by
  collect_intro_path "sum_3/Sum.inr_ne_inl"
  exact Sum.inr_ne_inl

example : decl_type% Sum.swap_swap := by
  collect_intro_path "sum_4/Sum.swap_swap"
  exact Sum.swap_swap

example : decl_type% le_total := by
  collect_intro_path "order_0/le_total"
  exact le_total

example : decl_type% lt_or_ge := by
  collect_intro_path "order_1/lt_or_ge"
  exact lt_or_ge


example : decl_type% lt_trichotomy := by
  collect_intro_path "order_3/lt_trichotomy"
  exact lt_trichotomy

example : decl_type% eq_or_ne := by
  collect_intro_path "order_4/eq_or_ne"
  exact eq_or_ne

example : decl_type% Nat.eq_zero_or_pos := by
  collect_intro_path "order_5/Nat.eq_zero_or_pos"
  exact Nat.eq_zero_or_pos


example : decl_type% Or.inl := by
  collect_intro_path "orcore_0/Or.inl"
  exact Or.inl

example : decl_type% Or.inr := by
  collect_intro_path "orcore_1/Or.inr"
  exact Or.inr

example : decl_type% Or.elim := by
  collect_intro_path "orcore_2/Or.elim"
  exact Or.elim

example : decl_type% Or.imp := by
  collect_intro_path "orcore_3/Or.imp"
  exact Or.imp

example : decl_type% Or.resolve_left := by
  collect_intro_path "orcore_4/Or.resolve_left"
  exact Or.resolve_left

example : decl_type% Or.resolve_right := by
  collect_intro_path "orcore_5/Or.resolve_right"
  exact Or.resolve_right

example : decl_type% Or.symm := by
  collect_intro_path "orcore_6/Or.symm"
  exact Or.symm

example : decl_type% Or.assoc := by
  collect_intro_path "orcore_7/Or.assoc"
  exact Or.assoc
