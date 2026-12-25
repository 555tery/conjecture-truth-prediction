import Lean
import TemporalTypeCodec
import Lean.Meta.Tactic.LibrarySearch
import Lean.Util.Heartbeats
import Lean.Util.CollectAxioms
import Lean.AddDecl
import Lean.Util.CollectLevelParams

open Lean Meta Elab Command
open Lean.Meta.LibrarySearch (DeclMod)

namespace TemporalTrace

private partial def arityBody (e : Expr) (n : Nat := 0) : Nat × Expr :=
  match e with
  | .forallE _ _ b _ => arityBody b (n+1)
  | _ => (n,e)

private partial def nodes : Expr → Nat
  | .app a b => 1 + nodes a + nodes b
  | .forallE _ a b _ => 1 + nodes a + nodes b
  | .lam _ a b _ => 1 + nodes a + nodes b
  | .letE _ t v b _ => 1 + nodes t + nodes v + nodes b
  | .mdata _ b => 1 + nodes b
  | .proj _ _ b => 1 + nodes b
  | _ => 1

private def head (e : Expr) : Option Name := e.getAppFn.constName?

private def overlap (a b : Array Name) : Nat :=
  a.foldl (fun c n => if b.contains n then c+1 else c) 0

private def oldImported (env : Environment) (name : Name) : Bool :=
  TemporalTypeCodec.isOldMathlib env name

private structure TargetSpec where
  type : Expr
  levelParams : List Name

private def orientationCode : DeclMod → Nat
  | .none => 0
  | .mp => 1
  | .mpr => 2

private def features (goal ty : Expr) (hints : Array Name) (orient : DeclMod) : Array Nat :=
  let (arity, body) := arityBody ty
  let gc := goal.getUsedConstants
  let bc := body.getUsedConstants
  let tc := ty.getUsedConstants
  #[nodes goal, nodes ty, nodes body, arity, gc.size, bc.size, tc.size, hints.size,
    if head goal == head body then 1 else 0,
    overlap gc bc, overlap gc tc, overlap hints tc, tc.size - overlap hints tc,
    orientationCode orient]

private structure Result where
  status : String
  residual : Nat := 0
  rawHB : Nat := 0
  kernelChecked : Bool := false
  axioms : Array String := #[]
  dependencies : Array String := #[]
  selectedSourceUsed : Bool := false

private def certify (info : TargetSpec) (xs : Array Expr) (goal : Expr)
    (cap : Nat) (candidate : Name) : MetaM Result := do
  let value ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars goal))
  if value.hasMVar then return {status := "unassigned_metavariables"}
  let env ← getEnv
  let deps := value.getUsedConstants
  if !((TemporalTypeCodec.refs value).all (oldImported env)) then
    return {status := "dependency_guard_rejected"}
  let name := `TraceKernel.certificate
  let decl : Declaration := .thmDecl {name := name, levelParams := info.levelParams, type := info.type, value := value}
  match env.addDeclCore (cap*1000).toUSize (2000 : Nat).toUSize decl none true with
  | .error _ => return {status := "kernel_rejected_or_bounded"}
  | .ok checked =>
    setEnv checked
    let axs ← collectAxioms name
    setEnv env
    let allowed := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !allowed then return {status := "axiom_guard_rejected", kernelChecked := true, axioms := axs.map toString}
    return {status := "certified", kernelChecked := true, axioms := axs.map toString, dependencies := deps.map toString, selectedSourceUsed := deps.contains candidate}

private def tryCandidate (info : TargetSpec) (xs : Array Expr)
    (target : Expr) (name : Name) (orient : DeclMod) (cap : Nat) : MetaM Result := do
  let initial ← saveState
  let start ← IO.getNumHeartbeats
  let available ← Lean.getRemainingHeartbeats
  if available == 0 then return {status := "global_budget_exhausted"}
  let localCap := min available (cap*1000)
  let result : Result ← withTheReader Core.Context (fun ctx => {ctx with initHeartbeats := start, maxHeartbeats := localCap}) do
    try
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      let ruleExpr ← Lean.Meta.LibrarySearch.mkLibrarySearchLemma name orient
      let applied ← try
        pure (some (← goal.mvarId!.apply ruleExpr {newGoals := .nonDependentFirst}))
      catch _ => pure none
      let some pending := applied | return {status := "apply_failed"}
      let residual := pending.length
      let closed ← try
        let remaining ← Lean.Meta.LibrarySearch.solveByElim [] false pending (maxDepth := 4)
        pure remaining.isEmpty
      catch _ => pure false
      if !closed then return {status := "stock_unresolved", residual := residual}
      let r ← certify info xs goal cap name
      return {r with residual := residual}
    catch _ => return {status := "engine_or_resource_unknown"}
  let finish ← IO.getNumHeartbeats
  restoreState initial
  let used := finish - start
  return {result with rawHB := used, status := if result.status != "certified" && used ≥ localCap then "resource_bound" else result.status}

private def rowJson (split family : String) (query : Name) (position : Nat) (candidate : Name)
    (orient : DeclMod) (f : Array Nat) (r : Result) : Json :=
  Json.mkObj [("split", toJson split),("family", toJson family),("query",toJson (toString query)),
    ("position",toJson position),("candidate",toJson (toString candidate)),
    ("orientation",toJson (orientationCode orient)),("features",toJson f),
    ("status",toJson r.status),("residualAfterApply",toJson r.residual),
    ("rawHeartbeats",toJson r.rawHB),("kernelChecked",toJson r.kernelChecked),("axioms",toJson r.axioms),
    ("proofDirectDependencies",toJson r.dependencies),("selectedSourceUsed",toJson r.selectedSourceUsed)]

def traceDecoded (split family taskId : String) (absentTarget : Name)
    (statement : Expr) (levelParams : List Name) (limit cap : Nat) : MetaM Unit := do
  let env ← getEnv
  if env.contains absentTarget then throwError "future target exists in old snapshot: {absentTarget}"
  let type := statement
  if type.hasMVar || type.hasFVar then throwError "statement is not closed"
  unless ← isProp type do throwError "statement is not a proposition"
  if !((TemporalTypeCodec.refs type).all (oldImported env)) then
    throwError "statement refers to a declaration not imported in old snapshot"
  let info : TargetSpec := {type := type, levelParams := levelParams}
  forallTelescopeReducing info.type fun xs target => do
    let mut hints : Array Name := #[]
    for x in xs do
      for n in (← inferType x).getUsedConstants do
        if !hints.contains n then hints := hints.push n
    let found ← Lean.Meta.LibrarySearch.libSearchFindDecls target
    let filtered := found.filter (fun pair => oldImported env pair.1 &&
      (match env.find? pair.1 with
      | some (.thmInfo _) => true
      | _ => false))
    let slate := filtered.extract 0 (min limit filtered.size)
    let mut certified := 0
    for i in [:slate.size] do
      let (name, orient) := slate[i]!
      let ci ← getConstInfo name
      let f := features target ci.type hints orient
      let result ← tryCandidate info xs target name orient cap
      if result.status == "certified" then certified := certified + 1
      let row := rowJson split family absentTarget i name orient f result
      logInfo m!"TRACE_ROW {row.compress}"
    let summary := Json.mkObj [("split",toJson split),("family",toJson family),("task_id",toJson taskId),
      ("query",toJson (toString absentTarget)),("status",toJson "completed_slate"),
      ("rawCandidates",toJson found.size),("eligibleCandidates",toJson filtered.size),
      ("tested",toJson slate.size),("certified",toJson certified),
      ("truncated",toJson (decide (slate.size < filtered.size))),("candidateCapUserHeartbeats",toJson cap),
      ("futureTargetAbsent",toJson true)]
    logInfo m!"TRACE_QUERY {summary.compress}"

syntax (name := tracePacketCmd) "#trace_type_only" str str str str "limit" num "cap" num : command

@[command_elab tracePacketCmd] def elabTracePacket : CommandElab := fun stx => do
  match stx with
  | `(command| #trace_type_only $s:str $f:str $t:str $file:str limit $l:num cap $b:num) =>
    let p ← TemporalTypeCodec.loadPacket file.getString
    let env ← getEnv
    TemporalTypeCodec.liftDecode (TemporalTypeCodec.oldKernelCheck env p b.getNat)
    liftTermElabM do
      traceDecoded s.getString f.getString t.getString p.target p.type p.levelParams l.getNat b.getNat
  | _ => throwUnsupportedSyntax

end TemporalTrace
