namespace ProofStateGraph
open Lean Meta Elab Tactic MorphismGraph

structure ScopeRoot where
  params : List Name
  expr : Expr
  localSlots : Array Nat
  isProp : Bool

def encodeRoots (env : Environment) (specs : Array ScopeRoot) (maxDepth : Nat) : ExtractM (Array Json) := do
  let mut roots := #[]
  for spec in specs do
    modify fun st => { st with exprMemo := {} }
    let id ← encodeExpr spec.params 0 spec.expr
    roots := roots.push (Json.mkObj [
      ("role", toJson "goal"), ("expr", toJson id),
      ("universeArity", toJson spec.params.length),
      ("localBinderCount", toJson spec.localSlots.size), ("orientation", toJson (0 : Nat))])
  let mut i := 0
  while true do
    let s ← get
    if i ≥ s.names.size then break
    let n := s.names[i]!
    unless (env.getModuleIdxFor? n).isSome do throw s!"Non-imported dependency: {n}"
    let depth := s.depths[i]!
    if depth ≤ maxDepth then
      match env.find? n with
      | none => throw s!"Declaration not found: {n}"
      | some ci =>
        modify fun st => { st with exprMemo := {} }
        let root ← encodeExpr ci.levelParams depth ci.type
        modify fun st => { st with typeRoots := st.typeRoots.insert i root }
    i := i + 1
  pure roots

def snapshot (goals : List MVarId) (maxDepth : Nat := 1) : MetaM (Json × Json) := do
  let env ← getEnv
  let mut slots : Std.HashMap FVarId Nat := {}
  let mut specs : Array ScopeRoot := #[]
  for goal in goals do
    if ← goal.isAssigned then throwError "Assigned goal in active snapshot"
    let (xs, p, closed) ← goal.withContext do
      let xs := (← getLCtx).getFVars
      let ty ← instantiateMVars (← goal.getType)
      let p ← isProp ty
      let closed ← mkForallFVars xs ty (usedOnly := false) (usedLetOnly := false)
        (generalizeNondepLet := false)
      pure (xs, p, (← instantiateMVars closed))
    if closed.hasMVar || closed.hasFVar then
      throwError "Open expression or universe metavariable: unsupported in closed-telescope pilot"
    let mut localSlots := #[]
    for x in xs do
      let id := x.fvarId!
      let i := (slots.get? id).getD slots.size
      slots := slots.insert id i
      localSlots := localSlots.push i
    let params := (Lean.collectLevelParams {} closed).params.toList
    specs := specs.push {params := params, expr := closed, localSlots := localSlots, isProp := p}
  match (encodeRoots env specs maxDepth).run {} with
  | .error msg => throwError "Graph export: {msg}"
  | .ok (roots, s) =>
    let syms := (Array.range s.names.size).map fun i =>
      let ci := env.find? s.names[i]!
      Json.mkObj [
        ("type", toJson (s.typeRoots.get? i)), ("value", Json.null),
        ("depth", toJson s.depths[i]!), ("kind", toJson (ci.map MorphismGraph.kind)),
        ("universeArity", toJson (ci.map fun c => c.levelParams.length))]
    let graph := Json.mkObj [
      ("schema", toJson "lean-proof-state-dag-v1"), ("maxDepth", toJson maxDepth),
      ("definitionValues", toJson false), ("rootRecords", toJson roots),
      ("symbols", toJson syms), ("nodes", toJson s.nodes)]
    let metadata := Json.mkObj [
      ("scope", toJson "focused-tactic-state"), ("goalCount", toJson specs.size),
      ("focusedClosed", toJson specs.isEmpty),
      ("goalKinds", toJson (specs.map fun s => if s.isProp then "prop" else "data")),
      ("localContextSlots", toJson (specs.map ScopeRoot.localSlots))]
    pure (graph, metadata)

elab "key_graph" p:str s:str n:num phase:str k:str a:str "(" t:tacticSeq ")" : tactic => do
  let (before, beforeScope) ← snapshot (← getUnsolvedGoals)
  evalTactic t
  let (after, afterScope) ← snapshot (← getUnsolvedGoals)
  let row := Json.mkObj [
    ("pair", toJson p.getString), ("side", toJson s.getString),
    ("step", toJson n.getNat), ("phase", toJson phase.getString),
    ("actionKind", toJson k.getString), ("actionFamily", toJson a.getString),
    ("before", before), ("after", after),
    ("beforeScope", beforeScope), ("afterScope", afterScope)]
  let some path ← IO.getEnv "KEY_GRAPH_OUT" | throwError "KEY_GRAPH_OUT required"
  let rowPath := path ++ "." ++ p.getString ++ "." ++ s.getString ++ "." ++ toString n.getNat
  IO.FS.writeFile ⟨rowPath⟩ (row.compress ++ "\n")
end ProofStateGraph
