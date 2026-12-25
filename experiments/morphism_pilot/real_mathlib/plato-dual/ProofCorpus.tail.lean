open Lean Elab Command
namespace ProofCorpus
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
private partial def mentions (n : Name) : Expr → Bool
  | .const m _ => n == m
  | .app f a => mentions n f || mentions n a
  | .lam _ ty b _ | .forallE _ ty b _ => mentions n ty || mentions n b
  | .letE _ ty v b _ => mentions n ty || mentions n v || mentions n b
  | .proj _ _ e | .mdata _ e => mentions n e
  | _ => false

private partial def anonBinders : Expr → Expr
  | .lam _ ty b bi => .lam .anonymous (anonBinders ty) (anonBinders b) bi
  | .forallE _ ty b bi => .forallE .anonymous (anonBinders ty) (anonBinders b) bi
  | .letE _ ty v b nd => .letE .anonymous (anonBinders ty) (anonBinders v) (anonBinders b) nd
  | .app f a => .app (anonBinders f) (anonBinders a)
  | .mdata _ e => anonBinders e
  | .proj n i e => .proj n i (anonBinders e)
  | e => e

private def proofOf (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.thmInfo tv) => if mentions ``sorryAx tv.value then none else some tv.value
  | _ => none

private partial def directAlias : Expr → Bool
  | .lam _ _ b _ | .mdata _ b => directAlias b
  | .app f _ => directAlias f
  | .const _ _ => true
  | _ => false

private def emit (env : Environment) (selected : Array Pair) (cohort : String) : CommandElabM Unit := do
  let names := (selected.foldl (fun xs p => xs.push p.a |>.push p.b) (#[] : Array Name)).qsort fun a b => decide (toString a < toString b)
  let mut ids : Std.HashMap Name String := {}
  let mut k : Nat := 0
  for n in names do
    if ids.contains n then throwError "non-disjoint pair {n}"
    ids := ids.insert n s!"g{k}"
    k := k+1
  let mut rows : Array Json := #[]
  let mut privateRows : Array Json := #[]
  let mut i : Nat := 0
  for p in selected do
    let some a := ids.get? p.a | throwError "missing source id"
    let some b := ids.get? p.b | throwError "missing target id"
    let some pa := proofOf env p.a | throwError "missing source theorem proof"
    let some pb := proofOf env p.b | throwError "missing target theorem proof"
    rows := rows.push (Json.mkObj [("pairId",toJson s!"p{i}"),("split",toJson p.split),("family",toJson p.family),("module",toJson p.moduleName),("sourceId",toJson a),("targetId",toJson b)])
    privateRows := privateRows.push (Json.mkObj [("pairId",toJson s!"p{i}"),("sourceName",toJson (toString p.a)),("targetName",toJson (toString p.b)),("sameRawProof",toJson ((⟨pa⟩ : ExprStructEq) == ⟨pb⟩)),("directReference",toJson (mentions p.a pb || mentions p.b pa)),("bothConstHeadProof",toJson (directAlias pa && directAlias pb))])
    i := i+1
  let dir := s!"/tmp/plato-proofs/{cohort}"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir ++ "/pairs.json") ((Json.arr rows).compress ++ "\n")
  IO.FS.writeFile (dir ++ "/evaluator-names.json") ((Json.arr privateRows).compress ++ "\n")
  let mut graphRows : Array String := #[]
  for n in names do
    let some id := ids.get? n | throwError "missing graph id"
    match (MorphismGraph.runExtract env #[n] 1 true).run {} with
    | .error e => throwError "graph extraction failed for {n}: {e}"
    | .ok (roots, s) =>
      let graph := MorphismGraph.graphJson env s roots 1 true
      graphRows := graphRows.push (Json.mkObj [("id",toJson id),("graph",graph)]).compress
  IO.FS.writeFile (dir ++ "/graphs.jsonl") (String.intercalate "\n" graphRows.toList ++ "\n")
  logInfo m!"PROOF_CORPUS {cohort} pairs={selected.size} independentGraphs={names.size}"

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
  emit env selected "registry"
  let mut byType : ExprStructMap (Array Name) := {}
  let mut candidates : Array Name := #[]
  for (n, info) in env.constants do
    unless theoremOnly env n do continue
    if (toString n).startsWith "_private" then continue
    let some m := moduleName? env n | continue
    let some _ := familyOf m | continue
    if (Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToDual.data n).isSome then continue
    candidates := candidates.push n
    let key : ExprStructEq := ⟨anonBinders info.type⟩
    byType := byType.insert key ((byType.get? key).getD #[] |>.push n)
  let mut used : Std.HashSet Name := {}
  let mut alternate : Array Pair := #[]
  let mut counts : Std.HashMap String Nat := {}
  let mut famCounts : Std.HashMap String Nat := {}
  let orderedNames := candidates.qsort fun a b => decide (toString a < toString b)
  for n in orderedNames do
    if used.contains n then continue
    let some info := env.find? n | continue
    let some m := moduleName? env n | continue
    let some (sp, fam) := familyOf m | continue
    if (counts.get? m).getD 0 >= 8 || (famCounts.get? fam).getD 0 >= 96 then continue
    let some p := proofOf env n | continue
    let key : ExprStructEq := ⟨anonBinders info.type⟩
    let peers := ((byType.get? key).getD #[]).qsort fun a b => decide (toString a < toString b)
    for b in peers do
      unless decide (toString n < toString b) && !used.contains b do continue
      unless moduleName? env b == some m do continue
      let some q := proofOf env b | continue
      if (⟨anonBinders p⟩ : ExprStructEq) == ⟨anonBinders q⟩ || mentions n q || mentions b p then continue
      used := used.insert n |>.insert b
      counts := counts.insert m ((counts.get? m).getD 0 + 1)
      famCounts := famCounts.insert fam ((famCounts.get? fam).getD 0 + 1)
      alternate := alternate.push ⟨n,b,m,sp,fam⟩
      break
  emit env alternate "same_type"
end ProofCorpus
