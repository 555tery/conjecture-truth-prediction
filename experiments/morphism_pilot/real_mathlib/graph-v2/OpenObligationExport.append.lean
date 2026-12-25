namespace OpenObligationExport
open Lean Meta Elab Command
open MorphismGraph
private structure RootSpec where
  role : String
  levelParams : List Name
  expr : Expr
  localBinders : Nat
  orientation : Nat
private def beforeModule (env : Environment) (cutoff : ModuleIdx) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some i => i.toNat < cutoff.toNat
private def orientationCode : Lean.Meta.LibrarySearch.DeclMod → Nat
  | .none => 0
  | .mp => 1
  | .mpr => 2
private def runRoots (env : Environment) (specs : Array RootSpec) (maxDepth : Nat)
    (allowed : Name → Bool) : ExtractM (Array Json) := do
  let mut roots := #[]
  for spec in specs do
    modify fun st => { st with exprMemo := {} }
    let id ← encodeExpr spec.levelParams 0 spec.expr
    roots := roots.push (Json.mkObj [
      ("role", toJson spec.role), ("expr", toJson id),
      ("universeArity", toJson spec.levelParams.length),
      ("localBinderCount", toJson spec.localBinders),
      ("orientation", toJson spec.orientation)])
  let mut i := 0
  while true do
    let s ← get
    if i ≥ s.names.size then break
    let n := s.names[i]!
    if !(allowed n) then throw s!"Forbidden dependency: {n}"
    let depth := s.depths[i]!
    if depth ≤ maxDepth then
      match env.find? n with
      | none => throw s!"Declaration not found: {n}"
      | some ci =>
        modify fun st => { st with exprMemo := {} }
        let root ← encodeExpr ci.levelParams depth ci.type
        modify fun st => { st with typeRoots := st.typeRoots.insert i root }
    i := i+1
  return roots
private def obligationJson (env : Environment) (s : GraphState) (roots : Array Json)
    (maxDepth : Nat) : Json :=
  let syms := (Array.range s.names.size).map fun i =>
    let ci := env.find? s.names[i]!
    Json.mkObj [
      ("type", toJson (s.typeRoots.get? i)),
      ("value", Json.null),
      ("depth", toJson s.depths[i]!),
      ("kind", toJson (ci.map MorphismGraph.kind)),
      ("universeArity", toJson (ci.map fun c => c.levelParams.length))]
  Json.mkObj [
    ("schema", toJson "lean-obligation-dag-v1"),
    ("maxDepth", toJson maxDepth),
    ("definitionValues", toJson false),
    ("rootRecords", toJson roots),
    ("symbols", toJson syms),
    ("nodes", toJson s.nodes)]
private def exportSlate (query : Name) (limit depth : Nat) (path : String) : MetaM Unit := do
  let env ← getEnv
  let some info := env.find? query | throwError "Unknown historical query"
  let some cutoff := env.getModuleIdxFor? query | throwError "Query must be imported"
  let allowed := beforeModule env cutoff
  unless info.type.getUsedConstants.all allowed do throwError "Query type uses nonhistorical declarations"
  forallTelescopeReducing info.type fun xs target => do
    unless ← isProp target do throwError "Query is not a proposition"
    let closedGoal ← mkForallFVars xs target
    let found ← Lean.Meta.LibrarySearch.libSearchFindDecls target
    let filtered := found.filter (fun pair => allowed pair.1 &&
      (match env.find? pair.1 with
      | some (.thmInfo _) => true
      | _ => false))
    let slate := filtered.extract 0 (min limit filtered.size)
    let mut graphs : Array Json := #[]
    let mut candidateMetadata : Array Json := #[]
    for i in [:slate.size] do
      let (name, orient) := slate[i]!
      let ci ← getConstInfo name
      let specs : Array RootSpec := #[
        {role := "goal", levelParams := info.levelParams, expr := closedGoal,
          localBinders := xs.size, orientation := 0},
        {role := "candidate", levelParams := ci.levelParams, expr := ci.type,
          localBinders := 0, orientation := orientationCode orient}]
      match (runRoots env specs depth allowed).run {} with
      | .error msg => throwError "Graph export rejected: {msg}"
      | .ok (roots,s) =>
        graphs := graphs.push (obligationJson env s roots depth)
        candidateMetadata := candidateMetadata.push (Json.mkObj [("position",toJson i),("candidate",toJson (toString name)),
          ("orientation",toJson (orientationCode orient))])
    liftIO <| IO.FS.writeFile path (String.intercalate "\n" (graphs.toList.map Json.compress) ++ "\n")
    liftIO <| IO.FS.writeFile (path ++ ".metadata.json")
      ((Json.mkObj [("query",toJson (toString query)),("labelFree",toJson true),
        ("candidates",toJson candidateMetadata)]).compress ++ "\n")
    logInfo m!"Graph-only old slate {query}: {graphs.size} rows, no candidate executed"
syntax (name := export_obligation_slate) "#export_obligation_slate" ident "limit" num "depth" num "to" str : command
@[command_elab export_obligation_slate] def elabExportSlate : CommandElab := fun stx =>
  match stx with
  | `(command| #export_obligation_slate $q:ident limit $l:num depth $d:num to $p:str) =>
    liftTermElabM do exportSlate q.getId l.getNat d.getNat p.getString
  | _ => throwUnsupportedSyntax
end OpenObligationExport
