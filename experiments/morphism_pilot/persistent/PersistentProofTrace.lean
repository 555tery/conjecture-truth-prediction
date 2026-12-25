import Mathlib
import Lean.Meta.Tactic.LibrarySearch
import Lean.Util.Heartbeats
import Lean.Util.CollectAxioms
import Lean.AddDecl

open Lean Meta Elab Command
open Lean.Meta.LibrarySearch (DeclMod)

namespace PersistentProofTrace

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
  elapsedNanos : Nat := 0
  proofCheckNanos : Nat := 0
  dependencies : Array String := #[]
  selectedSourceUsed : Bool := false

private def certify (cutoff : ModuleIdx) (info : ConstantInfo) (xs : Array Expr) (goal : Expr)
    (cap : Nat) (candidate : Name) : MetaM Result := do
  let value ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars goal))
  if value.hasMVar then return {status := "unassigned_metavariables"}
  let env ← getEnv
  let deps := value.getUsedConstants
  if !(deps.all (beforeModule env cutoff)) then
    return {status := "dependency_guard_rejected"}
  let name := `PersistentTraceKernel.certificate
  let decl : Declaration := .thmDecl {name := name, levelParams := info.levelParams, type := info.type, value := value}
  let checkStart ← IO.monoNanosNow
  match env.addDeclCore (cap*1000).toUSize (2000 : Nat).toUSize decl none true with
  | .error _ =>
    let checkEnd ← IO.monoNanosNow
    return {status := "kernel_rejected_or_bounded", proofCheckNanos := checkEnd - checkStart}
  | .ok checked =>
    setEnv checked
    let axs ← collectAxioms name
    setEnv env
    let checkEnd ← IO.monoNanosNow
    let allowed := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !allowed then return {status := "axiom_guard_rejected", kernelChecked := true, axioms := axs.map toString, proofCheckNanos := checkEnd - checkStart}
    return {status := "certified", kernelChecked := true, axioms := axs.map toString, proofCheckNanos := checkEnd - checkStart, dependencies := deps.map toString, selectedSourceUsed := deps.contains candidate}

private def tryCandidate (cutoff : ModuleIdx) (info : ConstantInfo) (xs : Array Expr)
    (target : Expr) (name : Name) (orient : DeclMod) (cap : Nat) : MetaM Result := do
  let wallStart ← IO.monoNanosNow
  let start ← IO.getNumHeartbeats
  let initial ← saveState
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
      let r ← certify cutoff info xs goal cap name
      return {r with residual := residual}
    catch _ => return {status := "engine_or_resource_unknown"}
  restoreState initial
  let finish ← IO.getNumHeartbeats
  let wallFinish ← IO.monoNanosNow
  let used := finish - start
  return {result with rawHB := used, elapsedNanos := wallFinish - wallStart, status := if result.status != "certified" && used ≥ localCap then "resource_bound" else result.status}

private def permute (size seed : Nat) : Array Nat := Id.run do
  let mut order := (List.range size).toArray
  let mut state := seed % 4294967296
  for i0 in [:size] do
    let i := size - i0 - 1
    state := (1664525 * state + 1013904223) % 4294967296
    let j := state % (i + 1)
    let a := order[i]!
    let b := order[j]!
    order := (order.set! i b).set! j a
  return order

private def rowJson (split family fingerprint : String) (query : Name) (position rep order runIndex : Nat)
    (candidate : Name) (orient : DeclMod) (f : Array Nat) (r : Result) : Json :=
  Json.mkObj [("split", toJson split),("family", toJson family),("query",toJson (toString query)),
    ("targetId",toJson (toString query)),("position",toJson position),("candidate",toJson (toString candidate)),
    ("candidateId",toJson (toString candidate ++ ":" ++ toString (orientationCode orient))),
    ("orientation",toJson (orientationCode orient)),("features",toJson f),
    ("repeat",toJson rep),("order",toJson order),("runIndex",toJson runIndex),
    ("success",toJson (r.status == "certified")),("verified",toJson (r.status == "certified")),
    ("status",toJson r.status),("residualAfterApply",toJson r.residual),
    ("rawHeartbeats",toJson r.rawHB),("elapsedNanos",toJson r.elapsedNanos),
    ("proofCheckNanos",toJson r.proofCheckNanos),("kernelChecked",toJson r.kernelChecked),
    ("axioms",toJson r.axioms),("proofDirectDependencies",toJson r.dependencies),
    ("selectedSourceUsed",toJson r.selectedSourceUsed),
    ("coldWarm",toJson "warm"),("environmentFingerprint",toJson fingerprint)]

private def traceDecl (split family : String) (query : Name) (limit cap repeats seed : Nat) : MetaM Unit := do
  if split != "train" && split != "val" then throwError "diagnostic trace permits only train/val"
  let fingerprint := (← IO.getEnv "PROOF_TRACE_ENV_FINGERPRINT").getD "unrecorded"
  let env ← getEnv
  let some info := env.find? query | throwError "predeclared target missing: {query}"
  let some cutoff := env.getModuleIdxFor? query | throwError "target must be imported: {query}"
  if !(info.type.getUsedConstants.all (beforeModule env cutoff)) then
    logInfo m!"PERSIST_QUERY {Json.compress (Json.mkObj [("split",toJson split),("family",toJson family),("query",toJson (toString query)),("status",toJson "ineligible_type_module")])}"
    return
  forallTelescopeReducing info.type fun xs target => do
    unless ← isProp target do throwError "target is not a proposition: {query}"
    let mut hints : Array Name := #[]
    for x in xs do
      for n in (← inferType x).getUsedConstants do
        if !hints.contains n then hints := hints.push n
    let generationStart ← IO.monoNanosNow
    let found ← Lean.Meta.LibrarySearch.libSearchFindDecls target
    let filtered := found.filter (fun pair => beforeModule env cutoff pair.1 &&
      (match env.find? pair.1 with
      | some (.thmInfo _) => true
      | _ => false))
    let slate := filtered.extract 0 (min limit filtered.size)
    let mut fs : Array (Array Nat) := #[]
    for (name, orient) in slate do
      let ci ← getConstInfo name
      fs := fs.push (features target ci.type hints orient)
    let generationFinish ← IO.monoNanosNow
    for i in permute slate.size seed do
      let (name, orient) := slate[i]!
      let _ ← tryCandidate cutoff info xs target name orient cap
    let mut certified := 0
    for rep in [:repeats] do
      let order := permute slate.size (seed + 104729 * (rep+1))
      for j in [:order.size] do
        let i := order[j]!
        let (name, orient) := slate[i]!
        let result ← tryCandidate cutoff info xs target name orient cap
        if result.status == "certified" then certified := certified + 1
        logInfo m!"PERSIST_ROW {(rowJson split family fingerprint query i rep j (rep*slate.size+j) name orient fs[i]! result).compress}"
    let summary := Json.mkObj [("split",toJson split),("family",toJson family),("query",toJson (toString query)),
      ("targetId",toJson (toString query)),("status",toJson "completed_slate"),("rawCandidates",toJson found.size),
      ("eligibleCandidates",toJson filtered.size),("tested",toJson slate.size),("certifiedAttempts",toJson certified),
      ("truncated",toJson (decide (slate.size < filtered.size))),("candidateCapUserHeartbeats",toJson cap),
      ("warmupPasses",toJson 1),("repeats",toJson repeats),("seed",toJson seed),
      ("generationNanos",toJson (generationFinish-generationStart)),("environmentFingerprint",toJson fingerprint)]
    logInfo m!"PERSIST_QUERY {summary.compress}"

syntax (name := persistentTraceCmd) "#persistent_trace" str str ident "limit" num "cap" num "repeats" num "seed" num : command

@[command_elab persistentTraceCmd] def elabTraceDecl : CommandElab := fun stx =>
  match stx with
  | `(command| #persistent_trace $s:str $f:str $q:ident limit $l:num cap $b:num repeats $r:num seed $sd:num) =>
    liftTermElabM do traceDecl s.getString f.getString q.getId l.getNat b.getNat r.getNat sd.getNat
  | _ => throwUnsupportedSyntax

end PersistentProofTrace

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 2000

#persistent_trace "train" "list" List.length_pos_iff_ne_nil limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "train" "list" List.mem_pair limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "train" "list" List.mem_map_of_injective limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "train" "list" List.cons_injective limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "train" "finset" Finset.disjoint_union_left limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "train" "finset" Finset.disjoint_union_right limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "train" "finset" Finset.disjoint_of_subset_iff_left_eq_empty limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "val" "group" one_mul_eq_id limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "val" "group" mul_one_eq_id limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "val" "group" mul_left_comm limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "val" "group" mul_right_comm limit 24 cap 20000 repeats 5 seed 6841
#persistent_trace "val" "group" pow_mul_pow_sub limit 24 cap 20000 repeats 5 seed 6841

