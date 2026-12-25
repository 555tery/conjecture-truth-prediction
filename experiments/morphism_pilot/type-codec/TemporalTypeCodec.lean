import Lean
import Lean.AddDecl

open Lean Elab Command Meta

namespace TemporalTypeCodec

abbrev Decode := Except String

def tag (s : String) (xs : Array Json := #[]) : Json := Json.arr (#[toJson s] ++ xs)

def field (xs : Array Json) (i : Nat) : Decode Json :=
  match xs[i]? with
  | some x => .ok x
  | none => .error s!"missing array field {i}"

def fields (j : Json) (size : Nat) : Decode (Array Json) := do
  let xs ← j.getArr?
  if xs.size != size then throw s!"expected {size} array fields, got {xs.size}"
  return xs

def kind (j : Json) : Decode String := do
  (← field (← j.getArr?) 0).getStr?

partial def nameToJson : Name → Json
  | .anonymous => tag "a"
  | .str p s => tag "s" #[nameToJson p, toJson s]
  | .num p n => tag "n" #[nameToJson p, toJson n]

partial def nameFromJson (j : Json) : Decode Name := do
  match ← kind j with
  | "a" => let _ ← fields j 1; return .anonymous
  | "s" => let xs ← fields j 3; return .str (← nameFromJson (← field xs 1)) (← (← field xs 2).getStr?)
  | "n" => let xs ← fields j 3; return .num (← nameFromJson (← field xs 1)) (← (← field xs 2).getNat?)
  | _ => throw "unknown Name constructor"

partial def levelToJson : Level → Decode Json
  | .zero => pure (tag "z")
  | .succ u => do return tag "s" #[← levelToJson u]
  | .max u v => do return tag "max" #[← levelToJson u, ← levelToJson v]
  | .imax u v => do return tag "imax" #[← levelToJson u, ← levelToJson v]
  | .param n => do return tag "p" #[nameToJson n]
  | .mvar _ => throw "universe metavariable"

partial def levelFromJson (j : Json) : Decode Level := do
  match ← kind j with
  | "z" => let _ ← fields j 1; return .zero
  | "s" => let xs ← fields j 2; return .succ (← levelFromJson (← field xs 1))
  | "max" => let xs ← fields j 3; return .max (← levelFromJson (← field xs 1)) (← levelFromJson (← field xs 2))
  | "imax" => let xs ← fields j 3; return .imax (← levelFromJson (← field xs 1)) (← levelFromJson (← field xs 2))
  | "p" => let xs ← fields j 2; return .param (← nameFromJson (← field xs 1))
  | _ => throw "unknown Level constructor"

def binderToJson : BinderInfo → Json
  | .default => toJson (0 : Nat)
  | .implicit => toJson (1 : Nat)
  | .strictImplicit => toJson (2 : Nat)
  | .instImplicit => toJson (3 : Nat)

def binderFromJson (j : Json) : Decode BinderInfo := do
  match ← j.getNat? with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "unknown BinderInfo constructor"

partial def exprToJson : Expr → Decode Json
  | .bvar n => do return tag "bvar" #[toJson n]
  | .fvar _ => throw "free variable"
  | .mvar _ => throw "expression metavariable"
  | .sort u => do return tag "sort" #[← levelToJson u]
  | .const n us => do return tag "const" #[nameToJson n, Json.arr (← us.toArray.mapM levelToJson)]
  | .app f x => do return tag "app" #[← exprToJson f, ← exprToJson x]
  | .lam n t b bi => do return tag "lam" #[nameToJson n, ← exprToJson t, ← exprToJson b, binderToJson bi]
  | .forallE n t b bi => do return tag "forall" #[nameToJson n, ← exprToJson t, ← exprToJson b, binderToJson bi]
  | .letE n t v b q => do return tag "let" #[nameToJson n, ← exprToJson t, ← exprToJson v, ← exprToJson b, toJson q]
  | .lit (.natVal n) => do return tag "nat" #[toJson n]
  | .lit (.strVal s) => do return tag "str" #[toJson s]
  | .mdata _ e => exprToJson e
  | .proj n i e => do return tag "proj" #[nameToJson n, toJson i, ← exprToJson e]

partial def exprFromJson (j : Json) : Decode Expr := do
  match ← kind j with
  | "bvar" => let xs ← fields j 2; return .bvar (← (← field xs 1).getNat?)
  | "sort" => let xs ← fields j 2; return .sort (← levelFromJson (← field xs 1))
  | "const" =>
    let xs ← fields j 3
    let us ← (← (← field xs 2).getArr?).mapM levelFromJson
    return .const (← nameFromJson (← field xs 1)) us.toList
  | "app" => let xs ← fields j 3; return .app (← exprFromJson (← field xs 1)) (← exprFromJson (← field xs 2))
  | "lam" => let xs ← fields j 5; return .lam (← nameFromJson (← field xs 1)) (← exprFromJson (← field xs 2)) (← exprFromJson (← field xs 3)) (← binderFromJson (← field xs 4))
  | "forall" => let xs ← fields j 5; return .forallE (← nameFromJson (← field xs 1)) (← exprFromJson (← field xs 2)) (← exprFromJson (← field xs 3)) (← binderFromJson (← field xs 4))
  | "let" => let xs ← fields j 6; return .letE (← nameFromJson (← field xs 1)) (← exprFromJson (← field xs 2)) (← exprFromJson (← field xs 3)) (← exprFromJson (← field xs 4)) (← (← field xs 5).getBool?)
  | "nat" => let xs ← fields j 2; return .lit (.natVal (← (← field xs 1).getNat?))
  | "str" => let xs ← fields j 2; return .lit (.strVal (← (← field xs 1).getStr?))
  | "proj" => let xs ← fields j 4; return .proj (← nameFromJson (← field xs 1)) (← (← field xs 2).getNat?) (← exprFromJson (← field xs 3))
  | _ => throw "unknown Expr constructor"

partial def refs : Expr → List Name
  | .const n _ => [n]
  | .app f x => refs f ++ refs x
  | .lam _ t b _ | .forallE _ t b _ => refs t ++ refs b
  | .letE _ t v b _ => refs t ++ refs v ++ refs b
  | .mdata _ e => refs e
  | .proj n _ x => n :: refs x
  | _ => []

def importedFrom (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i]?

def isOldMathlib (env : Environment) (n : Name) : Bool :=
  match importedFrom env n with
  | none => false
  | some m => !(#[`TemporalTypeCodec, `TemporalReplay, `TemporalTrace, `ChronologicalProofTrace].contains m)

structure Packet where
  target : Name
  moduleName : Name
  levelParams : List Name
  type : Expr

def packetToJson (p : Packet) : Decode Json := do
  return Json.mkObj [("schema", toJson "temporal-type-only-v1"),
    ("target", nameToJson p.target), ("targetModule", nameToJson p.moduleName),
    ("levelParams", Json.arr (p.levelParams.toArray.map nameToJson)),
    ("type", ← exprToJson p.type)]

def packetFromJson (j : Json) : Decode Packet := do
  if (← (← j.getObjVal? "schema").getStr?) != "temporal-type-only-v1" then throw "wrong schema"
  let target ← nameFromJson (← j.getObjVal? "target")
  let moduleName ← nameFromJson (← j.getObjVal? "targetModule")
  let levelParams ← (← (← j.getObjVal? "levelParams").getArr?).mapM nameFromJson
  let type ← exprFromJson (← j.getObjVal? "type")
  return { target, moduleName, levelParams := levelParams.toList, type }

def targetNameMatch (n : Name) (requested : String) : Bool :=
  toString n == requested || (toString n).endsWith ("." ++ requested)

def resolveTarget (env : Environment) (moduleText nameText : String) : Except String Name := do
  let mut exact : Array Name := #[]
  let mut suffix : Array Name := #[]
  for (n, _) in env.constants do
    let origin := importedFrom env n
    if origin.isSome && (origin.map toString) == some moduleText then
      if toString n == nameText then exact := exact.push n
      else if targetNameMatch n nameText then suffix := suffix.push n
  if exact.size == 1 then return exact[0]!
  if exact.size == 0 && suffix.size == 1 then return suffix[0]!
  throw s!"target name not uniquely resolved in module {moduleText}: exact={exact.size}, suffix={suffix.size}"

def liftDecode (r : Decode α) : CommandElabM α :=
  match r with
  | .ok a => pure a
  | .error e => throwError "codec: {e}"

syntax (name := exportTypeCmd) "#export_type_only" str str str : command

@[command_elab exportTypeCmd] def elabExportType : CommandElab := fun stx => do
  match stx with
  | `(command| #export_type_only $modName:str $declName:str $file:str) =>
    let env ← getEnv
    let target ← liftDecode (resolveTarget env modName.getString declName.getString)
    let some info := env.find? target | throwError "missing target"
    let some origin := importedFrom env target | throwError "missing origin"
    let packet : Packet := {target, moduleName := origin, levelParams := info.levelParams, type := info.type}
    let j ← liftDecode (packetToJson packet)
    let roundtrip ← liftDecode (packetFromJson j)
    let j2 ← liftDecode (packetToJson roundtrip)
    unless j.compress == j2.compress do throwError "noncanonical type roundtrip"
    liftTermElabM do
      unless ← isDefEq packet.type roundtrip.type do throwError "type roundtrip not definitionally identical"
    liftIO <| IO.FS.writeFile file.getString (j.compress ++ "\n")
    logInfo m!"TEMPORAL_EXPORT_OK {target}"
  | _ => throwUnsupportedSyntax

def loadPacket (file : String) : CommandElabM Packet := do
  let s ← liftIO <| IO.FS.readFile file
  let j ← liftDecode (Json.parse s)
  liftDecode (packetFromJson j)

def kernelAddChecked (env : Environment) (heartbeats : USize) (decl : Declaration) : Except Kernel.Exception Environment := by
  first
  | exact env.addDeclCore heartbeats (2000 : Nat).toUSize decl none true
  | exact env.addDeclCore heartbeats decl none true

def oldKernelCheck (env : Environment) (p : Packet) (cap : Nat) : Except String Unit := do
  if env.contains p.target then throw "target already exists in old snapshot"
  if p.type.hasMVar || p.type.hasFVar then throw "open expression"
  let missing := (refs p.type).filter (fun n => !env.contains n || !isOldMathlib env n)
  if !missing.isEmpty then throw s!"old imports missing or forbidden: {missing.map toString}"
  let witness := `TemporalTypeCodec.checkOnly.neverInstalled
  if env.contains witness then throw "temporary declaration name collision"
  let decl : Declaration := .axiomDecl {name := witness, levelParams := p.levelParams, type := p.type, isUnsafe := false}
  match kernelAddChecked env (cap*1000).toUSize decl with
  | .ok _ => return ()
  | .error _ => throw "old kernel rejected type or resource bound"

syntax (name := checkTypeCmd) "#check_type_only" str "cap" num : command

@[command_elab checkTypeCmd] def elabCheckType : CommandElab := fun stx => do
  match stx with
  | `(command| #check_type_only $file:str cap $b:num) =>
    let env ← getEnv
    let p ← loadPacket file.getString
    liftDecode (oldKernelCheck env p b.getNat)
    let prop ← liftTermElabM <| isProp p.type
    logInfo m!"TEMPORAL_REPLAY_OK proposition={prop} targetAbsent=true"
  | _ => throwUnsupportedSyntax

end TemporalTypeCodec
