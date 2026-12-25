open Lean Elab Command
namespace DualRegistry
structure Pair where
  a : Name
  b : Name
  moduleName : String
  split : String
  family : String
  deriving Inhabited
private def moduleName? (env : Environment) (n : Name) : Option String := do
  let i ← env.getModuleIdxFor? n
  let m ← env.header.moduleNames[i.toNat]?
  return toString m
private def familyOf (m : String) : Option (String × String) :=
  if m.startsWith "Mathlib.Order.Interval" then some ("validation", "interval")
  else if m.startsWith "Mathlib.Topology.Order" then some ("validation", "topology_order")
  else if m.startsWith "Mathlib.Order.Hom" then some ("test", "order_hom")
  else if m.startsWith "Mathlib.Order.Monotone" then some ("test", "monotone")
  else if m.startsWith "Mathlib.Algebra.Order" then some ("test", "ordered_algebra")
  else if m.startsWith "Mathlib.Order." then some ("train", "order_core")
  else none
private def theoremOnly (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) => true
  | _ => false
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut all : Array Pair := #[]
  for (n, info) in env.constants do
    unless theoremOnly env n do continue
    let some m := moduleName? env n | continue
    let some (sp, fam) := familyOf m | continue
    let some b := Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToDual.data n | continue
    unless decide (toString n < toString b) do continue
    unless theoremOnly env b && (moduleName? env b == some m) do continue
    unless Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToDual.data b == some n do continue
    if (toString n).startsWith "_private" || (toString b).startsWith "_private" then continue
    all := all.push ⟨n,b,m,sp,fam⟩
  let ordered := all.qsort fun x y => decide (toString x.a < toString y.a)
  let mut selected : Array Pair := #[]
  let mut moduleCounts : Std.HashMap String Nat := {}
  let mut familyCounts : Std.HashMap String Nat := {}
  for p in ordered do
    let m := (moduleCounts.get? p.moduleName).getD 0
    let f := (familyCounts.get? p.family).getD 0
    unless m < 8 && f < 96 do continue
    moduleCounts := moduleCounts.insert p.moduleName (m+1)
    familyCounts := familyCounts.insert p.family (f+1)
    selected := selected.push p
  for sp in #["train", "validation", "test"] do
    unless selected.any (fun p => p.split == sp) do throwError "empty predefined split: {sp}"
  let names := (selected.foldl (fun xs p => xs.push p.a |>.push p.b) (#[] : Array Name)).qsort fun a b => decide (toString a < toString b)
  let mut ids : Std.HashMap Name String := {}
  let mut k : Nat := 0
  for n in names do
    if ids.contains n then throwError "non-disjoint dual pair {n}"
    ids := ids.insert n s!"g{k}"
    k := k+1
  let mut rows : Array Json := #[]
  let mut privateRows : Array Json := #[]
  let mut i : Nat := 0
  for p in selected do
    let some a := ids.get? p.a | throwError "missing source id"
    let some b := ids.get? p.b | throwError "missing target id"
    rows := rows.push (Json.mkObj [("pairId",toJson s!"p{i}"),("split",toJson p.split),("family",toJson p.family),("module",toJson p.moduleName),("sourceId",toJson a),("targetId",toJson b)])
    privateRows := privateRows.push (Json.mkObj [("pairId",toJson s!"p{i}"),("sourceName",toJson (toString p.a)),("targetName",toJson (toString p.b))])
    i := i+1
  IO.FS.createDirAll "/tmp/plato-dual"
  IO.FS.writeFile "/tmp/plato-dual/dual-pairs.json" ((Json.arr rows).compress ++ "\n")
  IO.FS.writeFile "/tmp/plato-dual/evaluator-names.json" ((Json.arr privateRows).compress ++ "\n")
  let mut graphRows : Array String := #[]
  for n in names do
    let some id := ids.get? n | throwError "missing graph id"
    match (MorphismGraph.runExtract env #[n] 1 false).run {} with
    | .error e => throwError "graph extraction failed for {n}: {e}"
    | .ok (roots, s) =>
      let graph := MorphismGraph.graphJson env s roots 1 false
      graphRows := graphRows.push (Json.mkObj [("id",toJson id),("graph",graph)]).compress
  IO.FS.writeFile "/tmp/plato-dual/dual-graphs.jsonl" (String.intercalate "\n" graphRows.toList ++ "\n")
  logInfo m!"DUAL_REGISTRY eligible={all.size} selected={selected.size} independentGraphs={names.size}"
end DualRegistry
