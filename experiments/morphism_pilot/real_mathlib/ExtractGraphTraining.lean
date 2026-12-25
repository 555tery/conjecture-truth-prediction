import Lean

open Lean

namespace MorphismGraph

structure GraphState where
  nodes : Array Json := #[]
  nodeIds : Std.HashMap String Nat := {}
  exprMemo : ExprStructMap Nat := {}
  symbolIds : Std.HashMap Name Nat := {}
  names : Array Name := #[]
  depths : Array Nat := #[]
  typeRoots : Std.HashMap Nat Nat := {}
  valueRoots : Std.HashMap Nat Nat := {}
  stringIds : Std.HashMap String Nat := {}
  strings : Array String := #[]
  deriving Inhabited

abbrev ExtractM := StateT GraphState (Except String)

def intern (tag : String) (fields : Array Json := #[]) : ExtractM Nat := do
  let node := Json.arr (#[toJson tag] ++ fields)
  let key := node.compress
  let s ← get
  match s.nodeIds.get? key with
  | some i => return i
  | none =>
    let i := s.nodes.size
    set { s with nodes := s.nodes.push node, nodeIds := s.nodeIds.insert key i }
    return i

def symbol (n : Name) (depth : Nat) : ExtractM Nat := do
  let s ← get
  match s.symbolIds.get? n with
  | some i => return i
  | none =>
    let i := s.names.size
    set { s with names := s.names.push n, depths := s.depths.push depth, symbolIds := s.symbolIds.insert n i }
    return i

def stringLiteral (v : String) : ExtractM Nat := do
  let s ← get
  match s.stringIds.get? v with
  | some i => return i
  | none =>
    let i := s.strings.size
    set { s with strings := s.strings.push v, stringIds := s.stringIds.insert v i }
    return i

def binderTag : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instanceImplicit"

partial def encodeLevel (params : List Name) (u : Level) : ExtractM Nat := do
  match u with
  | .zero => intern "levelZero"
  | .succ a => do
    let i ← encodeLevel params a
    intern "levelSucc" #[toJson i]
  | .max a b => do
    let i ← encodeLevel params a
    let j ← encodeLevel params b
    intern "levelMax" #[toJson i, toJson j]
  | .imax a b => do
    let i ← encodeLevel params a
    let j ← encodeLevel params b
    intern "levelIMax" #[toJson i, toJson j]
  | .param n =>
    match params.idxOf? n with
    | some i => intern "levelParam" #[toJson i]
    | none => throw "Undeclared universe parameter"
  | .mvar _ => throw "Unexpected level metavariable in declaration expression"

partial def encodeExpr (params : List Name) (depth : Nat) (e : Expr) : ExtractM Nat := do
  let key : ExprStructEq := ⟨e⟩
  let s ← get
  if let some i := s.exprMemo.get? key then
    return i
  let i ← match e with
    | .bvar k => intern "bvar" #[toJson k]
    | .fvar _ => throw "Unexpected free variable in declaration expression"
    | .mvar _ => throw "Unexpected expression metavariable in declaration expression"
    | .sort u => do
      let k ← encodeLevel params u
      intern "sort" #[toJson k]
    | .const n us => do
      let k ← symbol n (depth + 1)
      let ls ← us.mapM (encodeLevel params)
      intern "const" #[toJson k, toJson ls]
    | .app f x => do
      let fId ← encodeExpr params depth f
      let xId ← encodeExpr params depth x
      intern "app" #[toJson fId, toJson xId]
    | .lam _ ty body bi => do
      let t ← encodeExpr params depth ty
      let b ← encodeExpr params depth body
      intern "lam" #[toJson (binderTag bi), toJson t, toJson b]
    | .forallE _ ty body bi => do
      let t ← encodeExpr params depth ty
      let b ← encodeExpr params depth body
      intern "forall" #[toJson (binderTag bi), toJson t, toJson b]
    | .letE _ ty val body nondep => do
      let t ← encodeExpr params depth ty
      let v ← encodeExpr params depth val
      let b ← encodeExpr params depth body
      intern "let" #[toJson nondep, toJson t, toJson v, toJson b]
    | .lit (.natVal n) => intern "nat" #[toJson n]
    | .lit (.strVal v) => do
      let k ← stringLiteral v
      intern "string" #[toJson k]
    | .mdata _ body => encodeExpr params depth body
    | .proj n k x => do
      let j ← symbol n (depth + 1)
      let v ← encodeExpr params depth x
      intern "proj" #[toJson j, toJson k, toJson v]
  modify fun s => { s with exprMemo := s.exprMemo.insert key i }
  return i

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def runExtract (env : Environment) (requested : Array Name) (maxDepth : Nat) (includeDefinitions : Bool := false)
    (definitionWhitelist : Option (Array Name) := none) : ExtractM (Array Nat) := do
  let roots ← requested.mapM (fun n => symbol n 0)
  let mut i := 0
  while true do
    let s ← get
    if i ≥ s.names.size then break
    let n := s.names[i]!
    let depth := s.depths[i]!
    if depth ≤ maxDepth then
      match env.find? n with
      | none => throw s!"Declaration not found: {n}"
      | some ci =>
        modify fun st => { st with exprMemo := {} }
        let root ← encodeExpr ci.levelParams depth ci.type
        modify fun st => { st with typeRoots := st.typeRoots.insert i root }
        if includeDefinitions && roots.contains i &&
            (definitionWhitelist.map (fun ns => ns.contains n)).getD true then
          match ci with
          | .defnInfo dv =>
            modify fun st => { st with exprMemo := {} }
            let valRoot ← encodeExpr ci.levelParams depth dv.value
            modify fun st => { st with valueRoots := st.valueRoots.insert i valRoot }
          | _ =>
            if definitionWhitelist.isSome then
              throw s!"Requested pure-data value is not a definition: {n}"
            else pure ()
    i := i + 1
  return roots

def graphJson (env : Environment) (s : GraphState) (roots : Array Nat) (maxDepth : Nat) (includeDefinitions : Bool := false) : Json :=
  let syms := (Array.range s.names.size).map fun i =>
    let ci := env.find? s.names[i]!
    Json.mkObj [
      ("type", toJson (s.typeRoots.get? i)),
      ("value", toJson (s.valueRoots.get? i)),
      ("depth", toJson s.depths[i]!),
      ("kind", toJson (ci.map kind)),
      ("universeArity", toJson (ci.map fun c => c.levelParams.length))]
  Json.mkObj [
    ("schema", toJson "lean-expr-dag-v1"),
    ("maxDepth", toJson maxDepth),
    ("definitionValues", toJson includeDefinitions),
    ("roots", toJson roots),
    ("symbols", toJson syms),
    ("nodes", toJson s.nodes)]

def metadataJson (s : GraphState) : Json :=
  Json.mkObj [
    ("schema", toJson "lean-expr-dag-metadata-v1"),
    ("symbolNames", toJson (s.names.map toString)),
    ("stringLiterals", toJson s.strings)]

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun p part =>
    match part.toNat? with
    | some n => Name.num p n
    | none => Name.str p part) Name.anonymous

end MorphismGraph

def main (args : List String) : IO UInt32 := do
  match args with
  | graphPath :: metadataPath :: depthText :: tail =>
    let config : Bool × Option (Array Name) × List String ←
      match tail with
      | "--value-roots-file" :: path :: rest => do
        let content ← IO.FS.readFile path
        let ns := ((content.splitOn "\n").filter fun x => !x.isEmpty).toArray.map MorphismGraph.parseName
        pure (true, some ns, rest)
      | "--definitions" :: rest => pure (true, none, rest)
      | _ => pure (false, none, tail)
    let (includeDefinitions, definitionWhitelist, rest) := config
    let moduleText :: names := rest | do
      IO.eprintln "Module and declaration names are required."
      return 2
    if names.isEmpty then
      IO.eprintln "At least one declaration is required."
      return 2
    let some maxDepth := depthText.toNat? | do
      IO.eprintln "Depth must be a nonnegative integer."
      return 2
    Lean.initSearchPath (← Lean.findSysroot)
    let env ← Lean.importModules #[{ module := MorphismGraph.parseName moduleText }] {}
    let requested := names.toArray.map MorphismGraph.parseName
    if let some ns := definitionWhitelist then
      unless ns.all (fun n => requested.contains n) do
        IO.eprintln "Every pure-data value root must be listed among declaration roots."
        return 2
    match (MorphismGraph.runExtract env requested maxDepth includeDefinitions definitionWhitelist).run {} with
    | .error msg =>
      IO.eprintln msg
      return 1
    | .ok (roots, s) =>
      IO.FS.writeFile graphPath ((MorphismGraph.graphJson env s roots maxDepth includeDefinitions).compress ++ "\n")
      IO.FS.writeFile metadataPath ((MorphismGraph.metadataJson s).compress ++ "\n")
      IO.println s!"Extracted {roots.size} roots, {s.names.size} symbols, {s.nodes.size} nodes."
      return 0
  | _ =>
    IO.eprintln "Usage: lake env lean --run ExtractGraph.lean graph.json metadata.json DEPTH [--definitions|--value-roots-file FILE] MODULE DECL..."
    return 2

