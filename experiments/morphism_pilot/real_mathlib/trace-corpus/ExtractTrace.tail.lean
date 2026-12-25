open Lean Meta Elab
namespace TraceCorpus

structure ClosedGoal where
  expr : Expr
  params : List Name
  locals : Nat

def closedGoal (g : MVarId) : MetaM ClosedGoal := g.withContext do
  let xs := (← getLCtx).getFVars
  let e ← mkForallFVars xs (← instantiateMVars (← g.getType)) (usedOnly := false) (usedLetOnly := false) (generalizeNondepLet := false)
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasSorry then throwError "open or invalid goal telescope"
  return ⟨e, (Lean.collectLevelParams {} e).params.toList, xs.size⟩

private def moduleName? (env : Environment) (n : Name) : Option String := do
  let i ← env.getModuleIdxFor? n
  let m ← env.header.moduleNames[i.toNat]?
  return toString m

private def prohibitedSymbol (env : Environment) (n : Name) (split : String) : Bool :=
  let s := n.toString.toLower
  let excluded := ["jespers", "burnside", "skewbrace"].any fun key => (s.splitOn key).length > 1
  let m := (moduleName? env n).getD ""
  excluded || (split != "test" && m.startsWith "Mathlib.Order.Interval.Set.Basic") ||
    (split == "train" && m.startsWith "Mathlib.Data.Finset.Powerset")

def rawGraph (env : Environment) (goals : List ClosedGoal) (forbidden : Name) (split : String) : Except String Json := do
  let (records, s) ← ((do
    let mut records := #[]
    for g in goals do
      modify fun (s : MorphismGraph.GraphState) => {s with exprMemo := {}}
      let i ← MorphismGraph.encodeExpr g.params 0 g.expr
      records := records.push <| Json.mkObj [
        ("role", toJson "goal"), ("expr", toJson i),
        ("universeArity", toJson g.params.length), ("localBinderCount", toJson g.locals),
        ("orientation", toJson 0)]
    let _ ← MorphismGraph.runExtract env #[] 1 false
    pure records) : MorphismGraph.ExtractM (Array Json)).run {}
  if s.names.contains forbidden then throw "circular target reference"
  if s.names.any (fun n => prohibitedSymbol env n split) then throw "excluded dependency"
  let syms := (Array.range s.names.size).map fun i =>
    let ci := env.find? s.names[i]!
    Json.mkObj [("type", toJson (s.typeRoots.get? i)), ("value", Json.null),
      ("depth", toJson s.depths[i]!), ("kind", toJson (ci.map MorphismGraph.kind)),
      ("universeArity", toJson (ci.map fun c => c.levelParams.length))]
  return Json.mkObj [("schema", toJson "lean-proof-state-dag-v1"),
    ("maxDepth", toJson 1), ("definitionValues", toJson false),
    ("rootRecords", Json.arr records), ("symbols", Json.arr syms), ("nodes", Json.arr s.nodes)]

def goalGraph (ctx : ContextInfo) (mctx : MetavarContext) (gs : List MVarId) (parent : Name) (split : String) : IO (Except String Json) := do
  try
    let goals ← ({ctx with mctx := mctx}).runMetaM {} (gs.mapM closedGoal)
    return rawGraph ctx.env goals parent split
  catch _ => return .error "open/invalid goal telescope"

def assignedRemovedGoals (ctx : ContextInfo) (ti : TacticInfo) : IO Bool := do
  try
    ({ctx with mctx := ti.mctxAfter}).runMetaM {} do
      for g in ti.goalsBefore do
        unless ti.goalsAfter.contains g do
          let some e ← getExprMVarAssignment? g | return false
          if e.hasSorry then return false
      return true
  catch _ => return false

def originalSyntax (s : Syntax) : Bool := match s.getHeadInfo with
  | .original .. => true
  | _ => false

def isAtomic (s : String) : Bool :=
  ["Lean.Parser.Tactic.simp", "Lean.Parser.Tactic.simpAll", "Lean.Parser.Tactic.rwSeq",
   "Lean.Parser.Tactic.rewriteSeq", "Lean.Parser.Tactic.exact", "Lean.Parser.Tactic.apply",
   "Lean.Parser.Tactic.rfl", "Lean.Parser.Tactic.intro", "Lean.Parser.Tactic.intros",
   "Lean.Parser.Tactic.constructor", "Lean.Parser.Tactic.assumption", "Lean.Parser.Tactic.left",
   "Lean.Parser.Tactic.right", "Lean.Parser.Tactic.refine", "Lean.Parser.Tactic.change"].contains s

def isContainer (s : String) : Bool :=
  s.startsWith "Lean.Parser.Tactic.tacticSeq" || s == "Lean.Parser.Term.byTactic" || s == "Lean.Parser.Term.byTactic'" || s == "by" ||
  s == "Lean.Parser.Tactic.nestedTactic" || s == "null" || s == "[anonymous]"

def theoremOK (env : Environment) (n : Name) : Bool := match env.find? n with
  | some (.thmInfo th) => !(th.type.hasSorry || th.value.hasSorry)
  | _ => false

structure Stats where
  emitted : Nat := 0
  skipped : Nat := 0
  unchanged : Nat := 0
  rejectedParent : Nat := 0
  rejectedAssignment : Nat := 0
  eligibleAtomic : Nat := 0
  events : Nat := 0
  blocks : Nat := 0

def eventMetadata (moduleName split eventKind : String) (ti : TacticInfo) (ctx? : Option ContextInfo)
    (blockId eventOrdinal : Option Nat) : Json :=
  Json.mkObj [
    ("kind", toJson eventKind), ("module", toJson moduleName), ("split", toJson split),
    ("theorem", toJson ((ctx?.bind (·.parentDecl?)).map toString)),
    ("tacticKind", toJson ti.stx.getKind.toString),
    ("sourceStart", toJson (ti.stx.getPos?.map (·.byteIdx))),
    ("sourceEnd", toJson (ti.stx.getTailPos?.map (·.byteIdx))),
    ("blockId", toJson blockId), ("eventOrdinal", toJson eventOrdinal),
    ("beforeGoalIds", toJson (ti.goalsBefore.map (fun g => g.name.toString))),
    ("afterGoalIds", toJson (ti.goalsAfter.map (fun g => g.name.toString)))]

partial def walk (finalEnv : Environment) (moduleName split : String)
    (rows events : IO.Ref (Array String)) (seen : IO.Ref (Std.HashSet String))
    (stats : IO.Ref Stats) : InfoTree → Option ContextInfo → Option Nat → IO Unit := go
where
  go tree ctx? blockId := do
    match tree with
    | .hole _ => pure ()
    | .context c child => go child (c.mergeIntoOuter? ctx?) blockId
    | .node i children =>
      let mut descend := true
      let mut childBlockId := blockId
      if let .ofTacticInfo ti := i then
        let k := ti.stx.getKind.toString
        if k == "Lean.Parser.Term.byTactic" || k == "Lean.Parser.Term.byTactic'" then
          let id := (← stats.get).blocks
          stats.modify fun s => {s with blocks := s.blocks + 1}
          childBlockId := some id
          events.modify fun rs => rs.push (eventMetadata moduleName split "block" ti ctx? childBlockId none).compress
        if originalSyntax ti.stx && !isContainer k then
          descend := false
          let ordinal := (← stats.get).events
          stats.modify fun s => {s with events := s.events + 1}
          events.modify fun rs => rs.push (eventMetadata moduleName split "event" ti ctx? childBlockId (some ordinal)).compress
          if isAtomic k && !ti.goalsBefore.isEmpty then
            stats.modify fun s => {s with eligibleAtomic := s.eligibleAtomic + 1}
            if let some ctx := ctx? then
              if let some parent := ctx.parentDecl? then
                if theoremOK finalEnv parent then
                  if ← assignedRemovedGoals ctx ti then
                    let b ← goalGraph ctx ti.mctxBefore ti.goalsBefore parent split
                    let a ← goalGraph ctx ti.mctxAfter ti.goalsAfter parent split
                    match b, a with
                    | .ok before, .ok after =>
                      if before.compress == after.compress then
                        stats.modify fun s => {s with unchanged := s.unchanged + 1}
                      else
                        let span := reprStr (ti.stx.getPos?, ti.stx.getTailPos?)
                        let key := parent.toString ++ ":" ++ span
                        unless (← seen.get).contains key do
                          seen.modify fun s => s.insert key
                          let r := Json.mkObj [
                            ("module", toJson moduleName), ("split", toJson split),
                            ("theorem", toJson parent.toString), ("tacticKind", toJson k),
                            ("span", toJson span), ("eventOrdinal", toJson ordinal), ("blockId", toJson childBlockId),
                            ("before", before), ("after", after),
                            ("focusedGoalsBefore", toJson ti.goalsBefore.length),
                            ("focusedGoalsAfter", toJson ti.goalsAfter.length)]
                          rows.modify fun rs => rs.push r.compress
                          stats.modify fun s => {s with emitted := s.emitted + 1}
                    | _, _ => stats.modify fun s => {s with skipped := s.skipped + 1}
                  else stats.modify fun s => {s with rejectedAssignment := s.rejectedAssignment + 1}
                else stats.modify fun s => {s with rejectedParent := s.rejectedParent + 1}
      if descend then
        for child in children do
          go child (i.updateContext? ctx?) childBlockId

end TraceCorpus

unsafe def main (args : List String) : IO UInt32 := do
  let [source, moduleName, split, output] := args | return 2
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let input ← IO.FS.readFile source
  let inputCtx := Parser.mkInputContext input source
  let opts := (({} : Options).setBool `Elab.async false).setBool `autoImplicit false
  let snap ← Lean.Language.Lean.process
    (fun stx => pure (.ok {
      imports := stx.imports, isModule := stx.isModule,
      mainModuleName := MorphismGraph.parseName moduleName, opts := opts })) none { inputCtx with }
  let all := (Lean.Language.toSnapshotTree snap).getAll
  if all.any (fun s => s.diagnostics.msgLog.hasErrors) then
    for s in all do
      for m in s.diagnostics.msgLog.toList do
        if m.severity == .error then IO.eprintln (← m.data.toString)
    return 1
  let some finalState := Lean.Language.Lean.waitForFinalCmdState? snap | return 1
  let some trees := Lean.Language.Lean.foldCmdSnaps? snap (#[] : Array InfoTree)
    (fun acc c => match c.elabSnap.infoTreeSnap.get.infoTree? with | some t => acc.push t | none => acc) | return 1
  let rows ← IO.mkRef (#[] : Array String)
  let events ← IO.mkRef (#[] : Array String)
  let seen ← IO.mkRef ({} : Std.HashSet String)
  let stats ← IO.mkRef ({} : TraceCorpus.Stats)
  for t in trees do TraceCorpus.walk finalState.env moduleName split rows events seen stats t none none
  let s ← stats.get
  IO.FS.writeFile output (String.intercalate "\n" (← rows.get).toList ++ "\n")
  IO.FS.writeFile (output ++ ".events") (String.intercalate "\n" (← events.get).toList ++ "\n")
  IO.println s!"TRACE_CORPUS {moduleName} eligible={s.eligibleAtomic} emitted={s.emitted} skippedOpenOrExcluded={s.skipped} unchanged={s.unchanged} rejectedParent={s.rejectedParent} rejectedAssignment={s.rejectedAssignment} events={s.events} blocks={s.blocks}"
  return if s.emitted > 0 then 0 else 1
