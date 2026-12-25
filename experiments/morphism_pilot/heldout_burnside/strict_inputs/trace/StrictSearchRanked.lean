import Lean
import StrictLearnedRanker
import Lean.Meta.Tactic.LibrarySearch
import Lean.Util.Heartbeats

open Lean Meta Elab Tactic

namespace StrictSearchRanked

register_option strictRankedTrace : Bool := { defValue := false, descr := "Record evaluator-only traces" }

private def traceEnabled : CoreM Bool := do
  return strictRankedTrace.get (← getOptions)

private def appendTrace (kind policy : String) (payload : Json) : IO Unit := do
  IO.FS.withFile s!"/tmp/strict-ranked-{kind}-{policy}.jsonl" .append fun h =>
    h.putStrLn payload.compress

inductive Step where
  | introduce
  | assume
  | reflexivity
  | localApply (e : Expr)
  | globalApply (n : Name)
  | globalConstraintFirst (n : Name)
  | localCases (f : FVarId)
  | stockProof
  | libraryApply (n : Name) (mod : Lean.Meta.LibrarySearch.DeclMod)

structure Entry where
  name : Name
  symbols : Array Name
  arity : Nat
  ordinal : Nat

structure Index where
  byHead : Std.HashMap Name (Array Entry) := {}
  wildcard : Array Entry := #[]
  size : Nat := 0
  termByHead : Std.HashMap Name (Array Entry) := {}
  termWildcard : Array Entry := #[]
  termSize : Nat := 0
  proofPrefixes : Array Name := #[]

private def headConst (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | _ => none

private partial def signature (e : Expr) (arity : Nat := 0) : Expr × Nat :=
  match e with
  | .forallE _ _ b _ => signature b (arity + 1)
  | _ => (e, arity)

private def inModule (env : Environment) (prefixes : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some idx =>
    match env.header.moduleNames[idx]? with
    | none => false
    | some modName => prefixes.any (fun p => p.isPrefixOf modName)

def makeIndex (prefixes termPrefixes : Array Name) : CoreM Index := do
  if prefixes.isEmpty && termPrefixes.isEmpty then return {}
  let env ← getEnv
  let mut index : Index := {proofPrefixes := prefixes}
  for (name, info) in env.constants do
    match info with
    | .thmInfo thm =>
      if !inModule env prefixes name then continue
      let (body, arity) := signature thm.type
      let entry : Entry := ⟨name, body.getUsedConstants, arity, index.size⟩
      index := match headConst body with
      | some head =>
        let bucket := (index.byHead.get? head).getD #[]
        { index with byHead := index.byHead.insert head (bucket.push entry), size := index.size + 1 }
      | none => {index with wildcard := index.wildcard.push entry, size := index.size + 1}
    | .defnInfo d =>
      if !inModule env termPrefixes name then continue
      let (body, arity) := signature d.type
      let entry : Entry := ⟨name, d.type.getUsedConstants, arity, index.termSize⟩
      index := match headConst body with
      | some head =>
        let bucket := (index.termByHead.get? head).getD #[]
        { index with termByHead := index.termByHead.insert head (bucket.push entry), termSize := index.termSize + 1 }
      | none => {index with termWildcard := index.termWildcard.push entry, termSize := index.termSize + 1}
    | _ => pure ()
  return index

private structure Ranked where
  entry : Entry
  overlap : Nat
  sameHead : Bool

private def rankLe (a b : Ranked) : Bool :=
  if a.sameHead != b.sameHead then a.sameHead
  else if a.overlap != b.overlap then decide (a.overlap > b.overlap)
  else if a.entry.arity != b.entry.arity then decide (a.entry.arity < b.entry.arity)
  else decide (a.entry.ordinal < b.entry.ordinal)

private def select (index : Index) (target : Expr) (limit : Nat) : Array Name := Id.run do
  if limit == 0 then return #[]
  let symbols := target.getUsedConstants
  let bucket := match headConst target with
    | some k => (index.byHead.get? k).getD #[]
    | none => #[]
  let rank (e : Entry) (sameHead : Bool) : Ranked :=
    ⟨e, e.symbols.foldl (fun c n => if symbols.contains n then c + 1 else c) 0, sameHead⟩
  let scored : Array Ranked := bucket.map (fun e => rank e true) ++
    index.wildcard.map (fun e => rank e false)
  let ordered := scored.qsort rankLe
  return (ordered.extract 0 (min limit ordered.size)).map (fun r => r.entry.name)

private def selectTerms (index : Index) (target : Expr) (hints : Array Name) (limit : Nat) : Array Name := Id.run do
  if limit == 0 then return #[]
  let symbols := target.getUsedConstants
  let bucket := match headConst target with
    | some k => (index.termByHead.get? k).getD #[]
    | none => #[]
  let rank (e : Entry) (sameHead : Bool) : Ranked :=
    ⟨e, e.symbols.foldl (fun c n => c + (if symbols.contains n then 2 else 0) + (if hints.contains n then 1 else 0)) 0, sameHead⟩
  let scored := bucket.map (fun e => rank e true) ++ index.termWildcard.map (fun e => rank e false)
  let ordered := scored.qsort rankLe
  return (ordered.extract 0 (min limit ordered.size)).map (fun r => r.entry.name)

private structure LibraryRank where
  name : Name
  orient : Lean.Meta.LibrarySearch.DeclMod
  score : Nat
  missing : Nat
  arity : Nat
  ordinal : Nat

private def libraryRankLt (a b : LibraryRank) : Bool :=
  if a.score != b.score then decide (a.score > b.score)
  else if a.missing != b.missing then decide (a.missing < b.missing)
  else if a.arity != b.arity then decide (a.arity < b.arity)
  else decide (a.ordinal < b.ordinal)

private partial def featureNodes : Expr → Nat
  | .app a b => 1 + featureNodes a + featureNodes b
  | .forallE _ a b _ => 1 + featureNodes a + featureNodes b
  | .lam _ a b _ => 1 + featureNodes a + featureNodes b
  | .letE _ t v b _ => 1 + featureNodes t + featureNodes v + featureNodes b
  | .mdata _ b => 1 + featureNodes b
  | .proj _ _ b => 1 + featureNodes b
  | _ => 1

private def featureOverlap (a b : Array Name) : Nat :=
  a.foldl (fun c n => if b.contains n then c+1 else c) 0

private def featureOrientation : Lean.Meta.LibrarySearch.DeclMod → Nat
  | .none => 0
  | .mp => 1
  | .mpr => 2

private def proofCandidateFeatures (goal ty : Expr) (hints : Array Name)
    (orient : Lean.Meta.LibrarySearch.DeclMod) : Array Nat :=
  let (body, arity) := signature ty
  let gc := goal.getUsedConstants
  let bc := body.getUsedConstants
  let tc := ty.getUsedConstants
  #[featureNodes goal, featureNodes ty, featureNodes body, arity, gc.size, bc.size, tc.size, hints.size,
    if headConst goal == headConst body then 1 else 0,
    featureOverlap gc bc, featureOverlap gc tc, featureOverlap hints tc, tc.size - featureOverlap hints tc,
    featureOrientation orient]

private def structuralScore (f : Array Nat) : Int := Id.run do
  let head := min 1 f[8]!
  let dice := 2000 * f[9]! / max 1 (f[4]! + f[5]!)
  let typeCover := 1000 * f[10]! / max 1 f[6]!
  let ctxCover := 1000 * f[11]! / max 1 f[6]!
  let shape := 1000 * min f[0]! f[2]! / max 1 (max f[0]! f[2]!)
  return (4000*(Int.ofNat head) + 4*(Int.ofNat dice) + 2*(Int.ofNat ctxCover) + Int.ofNat typeCover + Int.ofNat shape - 30*Int.ofNat (min 128 f[3]!) - 10*Int.ofNat (min 128 f[12]!))

private structure ReorderedLibrary where
  entry : LibraryRank
  score : Int
  ordinal : Nat

private def reorderedLt (a b : ReorderedLibrary) : Bool :=
  if a.score != b.score then decide (a.score > b.score)
  else decide (a.ordinal < b.ordinal)

private def libraryCandidates (index : Index) (target : Expr) (hints featureHints : Array Name) (limit : Nat) (policy : String) (visit round pathDepth attemptStart libraryOffset : Nat) : MetaM (Array Step × Nat × Nat) := do
  if limit == 0 || index.proofPrefixes.isEmpty then return (#[], 0, 0)
  let found ← Lean.Meta.LibrarySearch.libSearchFindDecls target
  let env ← getEnv
  let goalSymbols := target.getUsedConstants
  let mut ranked : Array LibraryRank := #[]
  for (name, orient) in found do
    if !inModule env index.proofPrefixes name then continue
    if let some (.thmInfo info) := env.find? name then
      let (_, arity) := signature info.type
      let full := info.type.getUsedConstants
      let score := full.foldl (fun c n => c + (if goalSymbols.contains n then 2 else 0) + (if hints.contains n then 1 else 0)) 0
      let missing := full.foldl (fun c n => if goalSymbols.contains n || hints.contains n then c else c+1) 0
      ranked := ranked.push ⟨name, orient, score, missing, arity, ranked.size⟩
  let ordered := ranked.qsort libraryRankLt
  let slate := ordered.extract 0 (min limit ordered.size)
  if policy == "baseline" then
    return (slate.map (fun r => Step.libraryApply r.name r.orient), 0, slate.size)
  let started ← IO.monoNanosNow
  let mut reranked : Array ReorderedLibrary := #[]
  for i in [:slate.size] do
    let some r := slate[i]? | throwError "internal library index out of bounds"
    let ci ← getConstInfo r.name
    let f := proofCandidateFeatures target ci.type featureHints r.orient
    let value := if policy == "learned" then StrictLearnedRanker.score f else structuralScore f
    reranked := reranked.push ⟨r, value, i⟩
  let sorted := reranked.qsort reorderedLt
  let reordered := sorted.map (fun r => Step.libraryApply r.entry.name r.entry.orient)
  let finished ← IO.monoNanosNow
  if policy == "learned" && (← traceEnabled) then
    let mut rows : Array Json := #[]
    for j in [:sorted.size] do
      let some r := sorted[j]? | throwError "trace index out of bounds"
      let ci ← getConstInfo r.entry.name
      let f := proofCandidateFeatures target ci.type featureHints r.entry.orient
      rows := rows.push (Json.mkObj [("name",toJson (toString r.entry.name)),
        ("orientation",toJson (featureOrientation r.entry.orient)), ("rawOrdinal",toJson r.entry.ordinal),
        ("baselineOrdinal",toJson r.ordinal),("finalOrdinal",toJson j),("actionOrdinal",toJson (libraryOffset+j)),
        ("baselineScore",toJson r.entry.score),("baselineMissing",toJson r.entry.missing),("arity",toJson r.entry.arity),
        ("features",toJson f),("learnedRaw",toJson (toString r.score)),
        ("structuralRaw",toJson (toString (structuralScore f)))])
    appendTrace "scores" policy (Json.mkObj [("visit",toJson visit),("round",toJson round),
      ("depth",toJson pathDepth),("attemptStart",toJson attemptStart),("candidates",toJson rows)])
  return (reordered, finished-started, slate.size)

private def localProjections (e : Expr) : MetaM (Array Expr) := do
  let type ← whnf (← inferType e)
  let some name := headConst type | return #[]
  let some info := getStructureInfo? (← getEnv) name | return #[]
  let mut result := #[]
  for i in [:min info.fieldNames.size 24] do
    let field := Expr.proj name i e
    try
      let _ ← inferType field
      result := result.push field
    catch _ => pure ()
  return result

private def available (index : Index) (limit : Nat) (policy : String) (visit round pathDepth attemptStart : Nat) : TacticM (Array Step × Nat × Nat × Nat) := withMainContext do
  let availableStart ← IO.monoNanosNow
  let goal ← getMainGoal
  let original ← instantiateMVars (← goal.getType)
  let target ← whnf original
  let key := headConst target
  let proofGoal ← isProp target
  let mut first : Array Step := #[.assume, .reflexivity]
  if proofGoal then first := first.push .stockProof
  if let .forallE _ _ _ _ := target then
    first := first.push .introduce
  if let some n := key then
    if let some (.inductInfo info) := (← getEnv).find? n then
      for ctor in info.ctors do
        first := first.push (.globalConstraintFirst ctor)
        first := first.push (.globalApply ctor)
  let mut nearLocal : Array Step := #[]
  let mut otherLocal : Array Step := #[]
  let mut eliminations : Array Step := #[]
  let mut projected : Array Expr := #[]
  let mut hints : Array Name := #[]
  let mut featureHints : Array Name := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      for symbol in decl.type.getUsedConstants do
        if hints.size < 96 && !hints.contains symbol then hints := hints.push symbol
        if policy != "baseline" && !featureHints.contains symbol then featureHints := featureHints.push symbol
      let action := Step.localApply decl.toExpr
      if headConst (signature decl.type).1 == key then
        nearLocal := nearLocal.push action
      else
        otherLocal := otherLocal.push action
      if projected.size < 48 then
        projected := projected ++ (← localProjections decl.toExpr)
      if eliminations.size < 8 && (← isProp decl.type) then
        if let some n := headConst (← whnf decl.type) then
          if let some (.inductInfo info) := (← getEnv).find? n then
            if info.numIndices == 0 && info.ctors.length ≤ 2 then
              eliminations := eliminations.push (.localCases decl.fvarId)
  let direct := projected.extract 0 (min projected.size 48)
  for field in direct do
    if projected.size < 64 then
      projected := projected ++ (← localProjections field)
  for field in projected.extract 0 (min projected.size 64) do
    let type ← inferType field
    if headConst (signature type).1 == key then
      nearLocal := nearLocal.push (.localApply field)
    else
      otherLocal := otherLocal.push (.localApply field)
  let mut typeTerms : Array Step := #[]
  if let .sort level := target then
    if level == .zero then
      typeTerms := #[.globalApply ``True, .globalApply ``False]
    else
      typeTerms := #[.globalApply ``Unit, .globalApply ``PUnit,
        .globalApply ``Prod, .globalApply ``Sum, .globalApply ``Subtype]
  let offset := first.size + nearLocal.size + eliminations.size + typeTerms.size
  let (library, rankNanos, rankedCount) ← if proofGoal then libraryCandidates index target hints featureHints limit policy visit round pathDepth attemptStart offset else pure (#[], 0, 0)
  let dataTerms := if proofGoal then #[] else (selectTerms index target hints limit).map Step.globalApply
  let availableFinish ← IO.monoNanosNow
  return (first ++ nearLocal ++ eliminations ++ typeTerms ++ dataTerms ++ library ++ otherLocal, rankNanos, availableFinish-availableStart, rankedCount)

private def perform : Step → TacticM Unit
  | .introduce => liftMetaTactic fun g => do
      let (_, next) ← g.intro1P
      pure [next]
  | .assume => liftMetaFinishingTactic fun g => g.assumption
  | .reflexivity => liftMetaFinishingTactic fun g => g.refl
  | .localApply e => liftMetaTactic fun g => g.apply e {newGoals := .all}
  | .globalApply n => liftMetaTactic fun g => g.applyConst n {newGoals := .all}
  | .globalConstraintFirst n => liftMetaTactic fun g => g.applyConst n {newGoals := .nonDependentFirst}
  | .localCases f => liftMetaTactic fun g => do
      return (← g.cases f).toList.map (·.mvarId)
  | .stockProof => liftMetaTactic fun g => do
      let gs ← Lean.Meta.LibrarySearch.solveByElim [] false [g] (maxDepth := 4)
      unless gs.isEmpty do throwError "stock proof obligation unresolved"
      return []
  | .libraryApply n orient => liftMetaTactic fun g => do
      let e ← Lean.Meta.LibrarySearch.mkLibrarySearchLemma n orient
      g.apply e {newGoals := .nonDependentFirst}

private def stepKind : Step → String
  | .introduce => "intro"
  | .assume => "assume"
  | .reflexivity => "refl"
  | .localApply _ => "local"
  | .globalApply _ => "global"
  | .globalConstraintFirst _ => "constraintFirst"
  | .localCases _ => "cases"
  | .stockProof => "stock"
  | .libraryApply _ _ => "libraryMatch"

private def describeStep : Step → String
  | .localApply e => s!"local:{reprStr e}"
  | .globalApply n => s!"global:{n}"
  | .globalConstraintFirst n => s!"constraintFirst:{n}"
  | .localCases f => s!"cases:{f.name}"
  | .libraryApply n orient => s!"libraryMatch:{n}:{featureOrientation orient}"
  | s => stepKind s

private def describePath (p : Array (Nat × Step)) : Array String :=
  p.map fun (n,s) => s!"{n}:{describeStep s}"

private def debugGoal (g : MVarId) : MetaM String := g.withContext do
  let mut rows : Array String := #[]
  for decl in ← getLCtx do
    let t ← instantiateMVars decl.type
    let pp ← ppExpr t
    let value ← match decl.value? with
      | none => pure ""
      | some v => return s!" := {(← ppExpr (← instantiateMVars v)).pretty}"
    rows := rows.push s!"{decl.fvarId.name} {decl.userName} : {pp.pretty}{value}"
  let t ← instantiateMVars (← g.getType)
  let pp ← ppExpr t
  return s!"{g.name}\n{String.intercalate "\n" rows.toList}\n⊢ {pp.pretty}\nrawTarget: {reprStr t}"

private def debugProof (g : MVarId) : MetaM (String × Bool × Bool × Array String) := g.withContext do
  let e ← instantiateMVars (mkMVar g)
  let pp ← ppExpr e
  return (s!"{pp.pretty}\nrawProof: {reprStr e}", !e.isMVar, e.hasMVar, e.getUsedConstants.map toString)

private structure StockTrace where
  attempt : Nat
  visit : Nat
  round : Nat
  pathDepth : Nat
  roundDepth : Nat
  path : Array String
  before : Array String
  proof : String
  proofAssigned : Bool
  proofHasMVars : Bool
  proofConstants : Array String
  pendingAfter : Nat
  wholeStateClosedImmediately : Bool
  branchUltimatelySolved : Bool := false
  backtracked : Bool := false
  deriving ToJson

private def headLabel (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => toString n
  | .forallE .. => "forall"
  | .sort _ => "sort"
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .proj .. => "projection"
  | _ => "other"

private def goalLabel : TacticM String := withMainContext do
  let original ← instantiateMVars (← (← getMainGoal).getType)
  let raw := headLabel original
  let reduced := headLabel (← whnf original)
  return if raw == reduced then raw else raw ++ "→" ++ reduced

private def bump (counts : List (String × Nat)) (key : String) : List (String × Nat) :=
  if counts.any (fun item => item.1 == key) then
    counts.map (fun item => if item.1 == key then (key, item.2 + 1) else item)
  else
    counts ++ [(key, 1)]

private structure Stats where
  nodes : Nat := 0
  maxDepth : Nat := 0
  tacticFailures : Nat := 0
  advances : Nat := 0
  backtracks : Nat := 0
  depthStops : Nat := 0
  headOverflow : Nat := 0
  stockCalls : Nat := 0
  stockClosed : Nat := 0
  stockRawHeartbeats : Nat := 0
  actionRawHeartbeats : Nat := 0
  rankCalls : Nat := 0
  rankedCandidates : Nat := 0
  rankingExtraNanos : Nat := 0
  availableNanos : Nat := 0
  heads : List (String × Nat) := []
  firstHeads : Array String := #[]
  stepCounts : List (String × Nat) := []
  stockTrace : Array StockTrace := #[]

private def recordNode (s : Stats) (label : String) (pathDepth : Nat) : Stats :=
  let known := s.heads.any (fun pair => pair.1 == label)
  { s with
    nodes := s.nodes + 1
    maxDepth := max s.maxDepth pathDepth
    heads := if known || s.heads.length < 48 then bump s.heads label else s.heads
    headOverflow := s.headOverflow + if known || s.heads.length < 48 then 0 else 1
    firstHeads := if s.firstHeads.size < 40 then s.firstHeads.push label else s.firstHeads }

private def countText (counts : List (String × Nat)) : String :=
  String.intercalate "," (counts.map fun pair => s!"{pair.1}:{pair.2}")

private def Stats.render (s : Stats) : String :=
  s!"nodes={s.nodes}; maxDepth={s.maxDepth}; advances={s.advances}; tacticFailures={s.tacticFailures}; backtracks={s.backtracks}; depthStops={s.depthStops}; stockCalls={s.stockCalls}; stockClosed={s.stockClosed}; stockRawHB={s.stockRawHeartbeats}; actionRawHB={s.actionRawHeartbeats}; rankCalls={s.rankCalls}; rankedCandidates={s.rankedCandidates}; rankingExtraNanos={s.rankingExtraNanos}; availableNanos={s.availableNanos}; heads={countText s.heads}; headOverflow={s.headOverflow}; steps={countText s.stepCounts}; firstHeads={String.intercalate "," s.firstHeads.toList}"

private partial def dfs (index : Index) (policy : String) (limit depth fuel pathDepth round : Nat) (path : Array (Nat × Step)) (stats : Stats) :
    TacticM (Bool × Nat × Stats) := do
  if (← getUnsolvedGoals).isEmpty then
    return (true, fuel, stats)
  let label ← goalLabel
  let mut stats := recordNode stats label pathDepth
  if depth == 0 then
    return (false, fuel, {stats with depthStops := stats.depthStops + 1})
  if fuel == 0 then
    return (false, fuel, stats)
  let debug ← traceEnabled
  let visit := stats.nodes
  let attemptStart := stats.stepCounts.foldl (fun c p => c+p.2) 0
  let (steps, rankingExtraNanos, availableNanos, rankedCount) ← available index limit policy visit round pathDepth attemptStart
  stats := {stats with rankCalls := stats.rankCalls + (if rankedCount > 0 then 1 else 0), rankedCandidates := stats.rankedCandidates + rankedCount, rankingExtraNanos := stats.rankingExtraNanos + rankingExtraNanos, availableNanos := stats.availableNanos + availableNanos}
  let mut remaining := fuel
  let mut actionIndex := 0
  for step in steps do
    if remaining == 0 then
      return (false, 0, stats)
    remaining := remaining - 1
    let actionOrdinal := actionIndex
    actionIndex := actionIndex+1
    stats := {stats with stepCounts := bump stats.stepCounts (stepKind step)}
    let attempt := stats.stepCounts.foldl (fun c p => c+p.2) 0
    let nextPath := if debug then path.push (attempt,step) else path
    let preGoals ← match step with
      | .stockProof => if debug then getUnsolvedGoals else pure []
      | _ => pure []
    let snapshot ← Tactic.saveState
    let (advanced, usedHB) ← Lean.withHeartbeats do
      try
        perform step
        pure true
      catch _ => pure false
    stats := {stats with actionRawHeartbeats := stats.actionRawHeartbeats + usedHB}
    if let .stockProof := step then
      stats := {stats with stockCalls := stats.stockCalls + 1, stockClosed := stats.stockClosed + (if advanced then 1 else 0), stockRawHeartbeats := stats.stockRawHeartbeats + usedHB}
    let tracedStock := debug && advanced && !preGoals.isEmpty
    if tracedStock then
      let after ← Tactic.saveState
      let pending := (← getUnsolvedGoals).length
      let g := preGoals.head!
      let (proof, assigned, hasMVars, constants) ← try debugProof g catch _ => pure ("<proof diagnostic failed>", false, true, #[])
      after.restore true
      snapshot.restore true
      let before ← try
        let texts ← preGoals.mapM fun g => do
          let t ← debugGoal g
          pure t
        pure texts.toArray
      catch _ => pure #["<goal diagnostic failed>"]
      after.restore true
      let row : StockTrace := {
        attempt, visit, round, pathDepth, roundDepth := depth+pathDepth,
        path := describePath nextPath, before, proof, proofAssigned := assigned,
        proofHasMVars := hasMVars, proofConstants := constants, pendingAfter := pending,
        wholeStateClosedImmediately := pending == 0 }
      stats := {stats with stockTrace := stats.stockTrace.push row}
    if debug && policy == "learned" then
      if let .libraryApply n orient := step then
        appendTrace "attempts" policy (Json.mkObj [("visit",toJson visit),("round",toJson round),
          ("attempt",toJson attempt),("depth",toJson pathDepth),("actionOrdinal",toJson actionOrdinal),
          ("name",toJson (toString n)),("orientation",toJson (featureOrientation orient)),
          ("advanced",toJson advanced),("rawHB",toJson usedHB),("pendingAfter",toJson (← getUnsolvedGoals).length)])
    if advanced then
      stats := {stats with advances := stats.advances + 1}
      let (solved, left, nextStats) ← dfs index policy limit (depth - 1) remaining (pathDepth+1) round nextPath stats
      remaining := left
      stats := nextStats
      if tracedStock then
        stats := {stats with stockTrace := stats.stockTrace.map fun r =>
          if r.attempt == attempt then {r with branchUltimatelySolved := solved, backtracked := !solved} else r}
      if debug && policy == "learned" then
        if let .libraryApply n orient := step then
          appendTrace "outcomes" policy (Json.mkObj [("visit",toJson visit),("attempt",toJson attempt),
            ("actionOrdinal",toJson actionOrdinal),("name",toJson (toString n)),
            ("orientation",toJson (featureOrientation orient)),("branchUltimatelySolved",toJson solved),
            ("backtracked",toJson (!solved))])
      if solved then return (true, remaining, stats)
      stats := {stats with backtracks := stats.backtracks + 1}
    else
      stats := {stats with tacticFailures := stats.tacticFailures + 1}
    snapshot.restore true
  return (false, remaining, stats)

def solve (modulePrefixes termPrefixes : Array Name) (limit depth budget : Nat) (policy : String) : TacticM Unit := do
  if policy != "baseline" && policy != "learned" && policy != "structural" then throwError "unsupported ranking policy"
  let start ← IO.monoNanosNow
  let index ← makeIndex modulePrefixes termPrefixes
  let indexedAt ← IO.monoNanosNow
  let snapshot ← Tactic.saveState
  let schedule := if depth ≤ 16 then #[depth] else #[8, 16, min 24 depth, min 32 depth, depth]
  let schedule := schedule.foldl (fun xs d => if xs.contains d then xs else xs.push d) (#[] : Array Nat)
  let mut remaining := budget
  let mut stats : Stats := {}
  let mut rounds : Array String := #[]
  for i in [:schedule.size] do
    let d := schedule[i]!
    let quota := if i+1 == schedule.size then remaining else remaining / (schedule.size - i)
    if quota == 0 && budget > 0 then continue
    let (solved, left, nextStats) ← withoutRecover (dfs index policy limit d quota 0 (i+1) #[] stats)
    let spent := quota - left
    remaining := remaining - spent
    stats := nextStats
    rounds := rounds.push s!"d{d}:{spent}"
    let finishedAt ← IO.monoNanosNow
    let msg := s!"policy={policy}; indexNanos={indexedAt-start}; solveNanos={finishedAt-start}; indexed={index.size}; dataIndexed={index.termSize}; attempts={budget-remaining}; rounds={String.intercalate "," rounds.toList}; {stats.render}"
    if solved then
      for row in stats.stockTrace do appendTrace "stock" policy (toJson row)
      logInfo m!"strict_ranked: success; {msg}"
      return
    snapshot.restore true
    if remaining == 0 then break
  let finishedAt ← IO.monoNanosNow
  for row in stats.stockTrace do appendTrace "stock" policy (toJson row)
  throwError "strict_ranked: unknown; policy={policy}; indexNanos={indexedAt-start}; solveNanos={finishedAt-start}; indexed={index.size}; dataIndexed={index.termSize}; attempts={budget-remaining}; rounds={String.intercalate "," rounds.toList}; {stats.render}"

syntax (name := strictAutoV4Tac) "strict_ranked" "[" ident,* "]" "terms" "[" ident,* "]"
  "limit" num "depth" num "budget" num "policy" str : tactic

@[tactic strictAutoV4Tac] def evalStrictAutoV4 : Tactic := fun stx =>
  match stx with
  | `(tactic| strict_ranked [$mods:ident,*] terms [$dataMods:ident,*] limit $l:num depth $d:num budget $b:num policy $p:str) => do
    let prefixes := mods.getElems.map (fun id => id.getId)
    let dataPrefixes := dataMods.getElems.map (fun id => id.getId)
    solve prefixes dataPrefixes l.getNat d.getNat b.getNat p.getString
  | _ => throwUnsupportedSyntax

set_option maxHeartbeats 2000000 in
theorem demoAutoEquality {α : Type} (a b : α) (h : a = b) : b = a := by
  strict_ranked [Init.Prelude] terms [] limit 128 depth 8 budget 2000 policy "baseline"

theorem demoUnitWitness : ∃ T : Type, Nonempty T := by
  strict_ranked [] terms [] limit 0 depth 8 budget 300 policy "baseline"

theorem demoProductWitness : ∃ T : Type, T = (Unit × Unit) := by
  strict_ranked [] terms [] limit 0 depth 6 budget 1000 policy "baseline"

theorem demoSumWitness : ∃ T : Type, T = Sum Unit Unit := by
  strict_ranked [] terms [] limit 0 depth 6 budget 1500 policy "baseline"

theorem demoFunctionWitness {α β : Type} (f : α → β) (a : α) : ∃ b, b = f a := by
  strict_ranked [] terms [] limit 0 depth 8 budget 400 policy "baseline"

theorem demoBacktrack (P Q : Prop) (q : Q) : P ∨ Q := by
  strict_ranked [] terms [] limit 0 depth 6 budget 200 policy "baseline"

structure Box (α : Type) where
  elem : α

def demoProjection (α : Type) (b : Box α) : α := by
  strict_ranked [] terms [] limit 0 depth 6 budget 300 policy "baseline"

theorem demoCases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  strict_ranked [] terms [] limit 0 depth 8 budget 800 policy "baseline"

theorem demoDependentSubtype (α : Type) (a : α) : ∃ t : {x : α // x = a}, t.val = a := by
  strict_ranked [] terms [] limit 0 depth 10 budget 1000 policy "baseline"

theorem demoDependentSum : ∃ s : Sum Unit Unit, ∃ t : {x : Sum Unit Unit // x = s}, t.val = s := by
  strict_ranked [] terms [] limit 0 depth 14 budget 1500 policy "baseline"

theorem demoDelayedWitness : ∃ n : Nat, n = 137 := by
  strict_ranked [] terms [] limit 0 depth 3 budget 30 policy "baseline"

run_cmd do
  let index ← Lean.Elab.Command.liftCoreM (makeIndex #[] #[`Init.Prelude])
  if index.termSize == 0 then throwError "empty data-term index"
  logInfo m!"generic data term index: {index.termSize} declarations"

set_option maxHeartbeats 3000000 in
theorem demoIndexedNat (n : Nat) : 0 + n = n := by
  strict_ranked [Init] terms [] limit 64 depth 8 budget 1000 policy "baseline"

set_option maxHeartbeats 3000000 in
theorem demoIndexedNatLearned (n : Nat) : 0 + n = n := by
  strict_ranked [Init] terms [] limit 64 depth 8 budget 1000 policy "learned"

set_option maxHeartbeats 3000000 in
theorem demoIndexedNatStructural (n : Nat) : 0 + n = n := by
  strict_ranked [Init] terms [] limit 64 depth 8 budget 1000 policy "structural"

theorem demoStockProof (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (h3 : P) : R := by
  strict_ranked [] terms [] limit 0 depth 6 budget 100 policy "baseline"

theorem demoUnknown (P : Prop) : P → P := by
  fail_if_success strict_ranked [] terms [] limit 0 depth 0 budget 0 policy "baseline"
  intro hp
  exact hp

end StrictSearchRanked

#print axioms StrictSearchRanked.demoAutoEquality
#print axioms StrictSearchRanked.demoUnitWitness
#print axioms StrictSearchRanked.demoProductWitness
#print axioms StrictSearchRanked.demoSumWitness
#print axioms StrictSearchRanked.demoFunctionWitness
#print axioms StrictSearchRanked.demoBacktrack
#print axioms StrictSearchRanked.demoProjection
#print axioms StrictSearchRanked.demoCases
#print axioms StrictSearchRanked.demoDependentSubtype
#print axioms StrictSearchRanked.demoDependentSum
#print axioms StrictSearchRanked.demoDelayedWitness
#print axioms StrictSearchRanked.demoIndexedNat
#print axioms StrictSearchRanked.demoIndexedNatLearned
#print axioms StrictSearchRanked.demoIndexedNatStructural
#print axioms StrictSearchRanked.demoStockProof
#print axioms StrictSearchRanked.demoUnknown


