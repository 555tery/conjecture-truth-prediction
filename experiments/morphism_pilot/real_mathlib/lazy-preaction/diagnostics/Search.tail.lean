open Lean Meta Elab Tactic

namespace LazyPreaction

set_option maxRecDepth 2048

-- WEIGHTS: generated from independently collected training data for the final run.
def modelWeights : Array (Array Int) := #[#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0]]

def symbolicScore (f : Array Int) (i : Nat) : Int :=
  match i with
  | 0 => 85 * f[0]!
  | 1 => 80 * f[1]! + 18 * f[3]!
  | 2 => 60 * f[2]!
  | 3 => 59 * f[2]!
  | 4 => 100 * f[4]! + 10
  | 5 => 75 * f[3]!
  | 6 => 32 * f[3]!
  | 7 => 9
  | 8 => 55 * f[5]!
  | 9 => 49 * f[6]!
  | 10 => 36 * f[7]!
  | 11 => 37 * f[8]!
  | _ => 0

def residual (f : Array Int) (i : Nat) : Int := Id.run do
  let w := modelWeights[i]!
  let mut z := w[0]!
  for j in [:f.size] do
    z := z + w[j+1]! * f[j]!
  return max (-50) (min 50 z)

def sideMatch : TacticM (Bool × Bool) := do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    if headName t != `Or then return (false,false)
    let xs := t.getAppArgs
    let mut l := false
    let mut r := false
    for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      l := l || ty == xs[0]!
      r := r || ty == xs[1]!
    return (l,r)

def order (mode : Nat) (f : Array Int) (n : Nat) (sides : Bool × Bool) : List Nat := Id.run do
  let indices := List.range n
  let rank (learn : Bool) (i : Nat) := symbolicScore f i + (if learn then residual f i else 0)
  let sorted (learn : Bool) := indices.mergeSort fun a b =>
    rank learn a > rank learn b || (rank learn a == rank learn b && a ≤ b)
  if mode == 0 then return indices
  let symbolic := sorted false
  if mode == 1 then return symbolic
  if mode == 3 then
    return indices.mergeSort fun a b =>
      symbolicScore f a > symbolicScore f b ||
      (symbolicScore f a == symbolicScore f b &&
        (residual f a > residual f b || (residual f a == residual f b && a ≤ b)))
  if mode == 4 then
    let sideRank (i : Nat) := symbolicScore f i +
      (if i == 2 && sides.1 then 2 else if i == 3 && sides.2 then 2 else 0)
    return indices.mergeSort fun a b => sideRank a > sideRank b ||
        (sideRank a == sideRank b && a ≤ b)
  let learned := sorted true
  let mut out : List Nat := []
  for k in [:n] do
    let pool := if k % 4 == 3 then symbolic else learned
    match pool.find? (fun i => !out.contains i) with
    | some i => out := out ++ [i]
    | none => pure ()
  return out

structure Stats where
  attempts : Nat := 0
  rejected : Nat := 0
  expanded : Nat := 0
  maxDepth : Nat := 0
  ties : Nat := 0
  zeroScore : Nat := 0
  sideDecisions : Nat := 0

partial def search (tactics : Array Syntax) (mode : Nat) (stats : IO.Ref Stats)
    (budget depth : Nat) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  if depth == 0 || (← stats.get).attempts >= budget then return false
  stats.modify fun s => {s with expanded := s.expanded + 1, maxDepth := max s.maxDepth (16-depth)}
  let f ← features
  let sides ← sideMatch
  let ranked := order mode f tactics.size sides
  if sides.1 != sides.2 then stats.modify fun s => {s with sideDecisions := s.sideDecisions + 1}
  let origin ← Tactic.saveState
  let mut remaining := ranked
  for i in ranked do
    if (← stats.get).attempts >= budget then break
    origin.restore
    let score := symbolicScore f i
    let tied := remaining.any fun j => j != i && symbolicScore f j == score
    remaining := remaining.filter (· != i)
    stats.modify fun s => {s with attempts := s.attempts + 1, ties := s.ties + (if tied then 1 else 0), zeroScore := s.zeroScore + (if score == 0 then 1 else 0)}
    let accepted ← try
      evalTactic tactics[i]!
      pure true
    catch _ =>
      stats.modify fun s => {s with rejected := s.rejected + 1}
      pure false
    if accepted then
      if ← search tactics mode stats budget (depth-1) then return true
  origin.restore
  return false

def certify (g : MVarId) : TacticM Unit := g.withContext do
  let xs := (← getLCtx).getFVars
  let p ← instantiateMVars (mkMVar g)
  let t ← instantiateMVars (← g.getType)
  let proof ← instantiateMVars (← mkLambdaFVars xs p)
  let typ ← instantiateMVars (← mkForallFVars xs t)
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars || proof.hasSorry ||
     typ.hasMVar || typ.hasFVar || typ.hasLooseBVars || typ.hasSorry then
    throwError "invalid open search certificate"
  let levels := (Lean.collectLevelParams (Lean.collectLevelParams {} typ) proof).params.toList
  let decl : Declaration := .thmDecl {name := `LazyPreaction.certificate, levelParams := levels, type := typ, value := proof}
  match (← getEnv).toKernelEnv.addDeclCore 0 4096 decl none with
  | .ok _ => pure ()
  | .error _ => throwError "kernel rejected search certificate"


elab "compare_lazy_preaction " id:str : tactic => do
  let root ← getMainGoal
  let origin ← Tactic.saveState
  let tactics ← bank
  for budget in [104,260] do
    let modes := if (id.getString.length + budget / 104) % 2 == 0 then [0,1,2,3,4] else [4,3,2,1,0]
    for mode in modes do
      origin.restore
      let stats ← IO.mkRef ({} : Stats)
      let h ← IO.getNumHeartbeats
      let t ← IO.monoMsNow
      let solved ← search tactics mode stats budget 16
      if solved then certify root
      let elapsed ← IO.monoMsNow
      let hearts ← IO.getNumHeartbeats
      let s ← stats.get
      IO.println s!"LAZY_PREACTION_RESULT {id.getString} {budget} {mode} {solved} {s.attempts} {s.rejected} {s.expanded} {s.maxDepth} {hearts-h} {elapsed-t}"
      IO.println s!"TIE_TRACE {id.getString} {budget} {mode} {s.ties} {s.zeroScore} {s.sideDecisions}"
  origin.restore

end LazyPreaction
