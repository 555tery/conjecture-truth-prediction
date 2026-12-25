import Mathlib
import Lean.Meta.Tactic.LibrarySearch
import Lean.Util.Heartbeats
import Lean.Util.CollectAxioms
import Lean.AddDecl

open Lean Meta Elab Command
open Lean.Meta.LibrarySearch (DeclMod)

namespace ProofObligationTrace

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

private def beforeModule (env : Environment) (cutoff : ModuleIdx) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some i => i.toNat < cutoff.toNat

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

private def certify (cutoff : ModuleIdx) (info : ConstantInfo) (xs : Array Expr) (goal : Expr)
    (cap : Nat) : MetaM Result := do
  let value ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars goal))
  if value.hasMVar then return {status := "unassigned_metavariables"}
  let env ← getEnv
  if !(value.getUsedConstants.all (beforeModule env cutoff)) then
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
    return {status := "certified", kernelChecked := true, axioms := axs.map toString}

private def tryCandidate (cutoff : ModuleIdx) (info : ConstantInfo) (xs : Array Expr)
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
      let r ← certify cutoff info xs goal cap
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
    ("rawHeartbeats",toJson r.rawHB),("kernelChecked",toJson r.kernelChecked),("axioms",toJson r.axioms)]

private def traceDecl (split family : String) (query : Name) (limit cap : Nat) : MetaM Unit := do
  let env ← getEnv
  let some info := env.find? query | throwError "predeclared target missing: {query}"
  let some cutoff := env.getModuleIdxFor? query | throwError "target must be imported: {query}"
  if !(info.type.getUsedConstants.all (beforeModule env cutoff)) then
    logInfo m!"TRACE_QUERY {Json.compress (Json.mkObj [("split",toJson split),("family",toJson family),("query",toJson (toString query)),("status",toJson "ineligible_type_module")])}"
    return
  forallTelescopeReducing info.type fun xs target => do
    unless ← isProp target do throwError "target is not a proposition: {query}"
    let mut hints : Array Name := #[]
    for x in xs do
      for n in (← inferType x).getUsedConstants do
        if !hints.contains n then hints := hints.push n
    let found ← Lean.Meta.LibrarySearch.libSearchFindDecls target
    let filtered := found.filter (fun pair => beforeModule env cutoff pair.1 &&
      (match env.find? pair.1 with
      | some (.thmInfo _) => true
      | _ => false))
    let slate := filtered.extract 0 (min limit filtered.size)
    let mut certified := 0
    for i in [:slate.size] do
      let (name, orient) := slate[i]!
      let ci ← getConstInfo name
      let f := features target ci.type hints orient
      let result ← tryCandidate cutoff info xs target name orient cap
      if result.status == "certified" then certified := certified + 1
      logInfo m!"TRACE_ROW {(rowJson split family query i name orient f result).compress}"
    let summary := Json.mkObj [("split",toJson split),("family",toJson family),("query",toJson (toString query)),
      ("status",toJson "completed_slate"),("rawCandidates",toJson found.size),
      ("eligibleCandidates",toJson filtered.size),("tested",toJson slate.size),("certified",toJson certified),
      ("truncated",toJson (decide (slate.size < filtered.size))),("candidateCapUserHeartbeats",toJson cap)]
    logInfo m!"TRACE_QUERY {summary.compress}"

syntax (name := traceDeclCmd) "#trace_obligation" str str ident "limit" num "cap" num : command

@[command_elab traceDeclCmd] def elabTraceDecl : CommandElab := fun stx =>
  match stx with
  | `(command| #trace_obligation $s:str $f:str $q:ident limit $l:num cap $b:num) =>
    liftTermElabM do traceDecl s.getString f.getString q.getId l.getNat b.getNat
  | _ => throwUnsupportedSyntax

end ProofObligationTrace

set_option maxHeartbeats 5000000
set_option maxRecDepth 2000

#trace_obligation "train" "list" List.length_pos_iff_ne_nil limit 24 cap 20000
#trace_obligation "train" "list" List.mem_pair limit 24 cap 20000
#trace_obligation "train" "list" List.mem_map_of_injective limit 24 cap 20000
#trace_obligation "train" "list" List.cons_injective limit 24 cap 20000
#trace_obligation "train" "finset" Finset.disjoint_union_left limit 24 cap 20000
#trace_obligation "train" "finset" Finset.disjoint_union_right limit 24 cap 20000
#trace_obligation "train" "finset" Finset.disjoint_of_subset_iff_left_eq_empty limit 24 cap 20000
#trace_obligation "val" "group" one_mul_eq_id limit 24 cap 20000
#trace_obligation "val" "group" mul_one_eq_id limit 24 cap 20000
#trace_obligation "val" "group" mul_left_comm limit 24 cap 20000
#trace_obligation "val" "group" mul_right_comm limit 24 cap 20000
#trace_obligation "val" "group" pow_mul_pow_sub limit 24 cap 20000
