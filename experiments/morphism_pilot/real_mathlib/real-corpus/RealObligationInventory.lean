
import Mathlib
import Lean

open Lean Elab Command

namespace RealObligationInventory

private def included : Array Name := #[
  `Mathlib.Data.List, `Mathlib.Data.Finset, `Mathlib.Data.Multiset, `Mathlib.Data.Fintype,
  `Mathlib.Data.Nat, `Mathlib.Data.Int, `Mathlib.Data.Rat, `Mathlib.Order,
  `Mathlib.Algebra.Ring, `Mathlib.Algebra.Module, `Mathlib.Algebra.BigOperators,
  `Mathlib.Algebra.Polynomial, `Mathlib.RingTheory.Polynomial, `Mathlib.LinearAlgebra,
  `Mathlib.Topology, `Mathlib.Analysis, `Mathlib.Combinatorics,
  `Mathlib.CategoryTheory, `Mathlib.MeasureTheory, `Mathlib.NumberTheory, `Mathlib.Geometry]

private def modulus : Nat := 2305843009213693951
private def stable (s : String) : Nat :=
  s.toList.foldl (fun h c => (h * 16777619 + c.toNat + 1) % modulus) 284693117
private def mix (a b : Nat) : Nat := (a * 16777619 + b + 1) % modulus

private def startsChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && startsChars as bs

private def containsChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | b :: bs => startsChars needle (b :: bs) || containsChars needle bs

private def banned (n : Name) : Bool :=
  let s := (toString n).toList
  ["Burnside", "burnside", "Jespers", "jespers", "Quandle", "quandle",
   "SkewBrace", "skewBrace", "YangBaxter", "yangBaxter", "YBE", "Rack",
   "GroupAction", "groupAction", "MulAction", "mulAction", "_private"].any
    (fun p => containsChars p.toList s)

private def beforeModule (env : Environment) (cutoff : ModuleIdx) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some i => i.toNat < cutoff.toNat

private partial def arity : Expr → Nat
  | .forallE _ _ b _ => 1 + arity b
  | _ => 0
private partial def nodes : Expr → Nat
  | .app a b => 1 + nodes a + nodes b
  | .forallE _ a b _ => 1 + nodes a + nodes b
  | .lam _ a b _ => 1 + nodes a + nodes b
  | .letE _ t v b _ => 1 + nodes t + nodes v + nodes b
  | .mdata _ b => 1 + nodes b
  | .proj _ _ b => 1 + nodes b
  | _ => 1

-- Binder names ignored; universe parameter names coarsened. Conservative
-- shape-hash collision rejection, not a proof of semantic equivalence.
private partial def levelShape : Level → Nat
  | .zero => 1
  | .succ u => mix 2 (levelShape u)
  | .max u v => mix (mix 3 (levelShape u)) (levelShape v)
  | .imax u v => mix (mix 4 (levelShape u)) (levelShape v)
  | .param _ => 5
  | .mvar _ => 6

private partial def shape : Expr → Nat
  | .bvar i => mix 1 i
  | .fvar _ => 2
  | .mvar _ => 3
  | .sort u => mix 4 (levelShape u)
  | .const n us => us.foldl (fun h u => mix h (levelShape u)) (mix 5 (stable (toString n)))
  | .app a b => mix (mix 6 (shape a)) (shape b)
  | .lam _ a b bi => mix (mix (mix 7 (stable (reprStr bi))) (shape a)) (shape b)
  | .forallE _ a b bi => mix (mix (mix 8 (stable (reprStr bi))) (shape a)) (shape b)
  | .letE _ t v b _ => mix (mix (mix 9 (shape t)) (shape v)) (shape b)
  | .lit l => mix 10 (stable (reprStr l))
  | .mdata _ b => shape b
  | .proj n i b => mix (mix (mix 11 (stable (toString n))) i) (shape b)

def inventory : CommandElabM Unit := do
  let env ← getEnv
  let mut total : Nat := 0
  for (name, info) in env.constants do
    match info with
    | .thmInfo thm =>
      let some idx := env.getModuleIdxFor? name | continue
      let some modName := env.header.moduleNames[idx]? | continue
      if !(included.any (fun p => p.isPrefixOf modName)) || banned modName || banned name then continue
      let n := nodes thm.type
      let a := arity thm.type
      if n < 8 || n > 600 || a == 0 || a > 24 then continue
      unless thm.type.getUsedConstants.all (fun c => !banned c && beforeModule env idx c) do continue
      let record := Json.mkObj [("query",toJson (toString name)),("module",toJson (toString modName)),
        ("moduleIdx",toJson idx.toNat),("typeNodes",toJson n),("arity",toJson a),
        ("shapeHash",toJson (toString (shape thm.type)))]
      logInfo m!"CORPUS_ELIGIBLE {Json.compress record}"
      total := total+1
    | _ => pure ()
  logInfo m!"CORPUS_INVENTORY_TOTAL {total}"

end RealObligationInventory

set_option maxHeartbeats 0 in
run_cmd RealObligationInventory.inventory

