import Lean.Data.Json
import Std.Data.TreeMap
import Std.Data.HashMap

open Lean

namespace DepFunCall

class Schema (α : Type) where
  schema : Json

def schemaOf (α : Type) [Schema α] : Json :=
  Schema.schema (α := α)

instance : Schema Json :=
  ⟨json% {}⟩

instance : Schema String :=
  ⟨json% { type: "string" }⟩

instance : Schema Bool :=
  ⟨json% { type: "boolean" }⟩

instance : Schema Nat :=
  ⟨json% { type: "integer" }⟩

instance : Schema Int :=
  ⟨json% { type: "integer" }⟩

instance : Schema Float :=
  ⟨json% { type: "number" }⟩

instance : Schema USize :=
  ⟨json% { type: "string" }⟩

instance : Schema UInt64 :=
  ⟨json% { type: "string" }⟩

instance [Schema α] : Schema (Array α) :=
  ⟨json% { type: "array", items: $(schemaOf α) }⟩

instance [Schema α] : Schema (List α) :=
  ⟨json% { type: "array", items: $(schemaOf α) }⟩

instance [Schema α] : Schema (Option α) :=
  ⟨json% { anyOf: [$(schemaOf α), { type: "null" }] }⟩

instance [Schema α] [Schema β] : Schema (α × β) :=
  ⟨json% {
    type: "array",
    minItems: 2,
    maxItems: 2,
    items: [$(schemaOf α), $(schemaOf β)]
  }⟩

instance {cmp} [Schema α] : Schema (Std.TreeMap String α cmp) :=
  ⟨json% { type: "object", additionalProperties: $(schemaOf α) }⟩

instance [Schema α] : Schema (Std.HashMap String α) :=
  ⟨json% { type: "object", additionalProperties: $(schemaOf α) }⟩

instance [ToJson α] : ToJson (Std.HashMap String α) where
  toJson m :=
    let fields := m.toList.map (fun (k, v) => (k, Lean.toJson v))
    Json.mkObj fields

instance [FromJson α] : FromJson (Std.HashMap String α) where
  fromJson? j := do
    let obj ← j.getObj?
    obj.foldlM (init := ({} : Std.HashMap String α)) fun m k v => do
      let val ← Lean.fromJson? (α := α) v
      return m.insert k val

structure Param where
  name : String
  ty : Type
  required : Bool
  schema : Json
  encodeField : ty → Option (String × Json)
  decodeField : Json → Except String ty

namespace Param

  def req (name : String) (α : Type) [Schema α] [ToJson α] [FromJson α] : Param :=
    { name := name
      ty := α
      required := true
      schema := schemaOf α
      encodeField := fun v => some (name, Lean.toJson v)
      decodeField := fun j => Lean.fromJson? (α := α) j }

  def opt (name : String) (α : Type) [Schema α] [ToJson α] [FromJson α] : Param :=
    { name := name
      ty := Option α
      required := false
      schema := schemaOf (Option α)
      encodeField := fun v =>
        match v with
        | none => none
        | some x => some (name, Lean.toJson x)
      decodeField := fun j => Lean.fromJson? (α := Option α) j }

  private def schemaWithDefault (schema defaultVal : Json) : Json :=
    match schema with
    | Json.obj _ => Json.setObjVal! schema "default" defaultVal
    | _ => schema

  /-- Optional field with a default; missing/null decodes to the default value. -/
  def optDefault (name : String) (α : Type) (default : α)
      [Schema α] [ToJson α] [FromJson α] : Param :=
    { name := name
      ty := α
      required := false
      schema := schemaWithDefault (schemaOf α) (Lean.toJson default)
      encodeField := fun v => some (name, Lean.toJson v)
      decodeField := fun j =>
        if j.isNull then
          return default
        else
          Lean.fromJson? (α := α) j }

  /-- Optional field with a default; encode omits values equal to the default. -/
  def optDefaultOmit (name : String) (α : Type) (default : α)
      [Schema α] [ToJson α] [FromJson α] [BEq α] : Param :=
    { name := name
      ty := α
      required := false
      schema := schemaWithDefault (schemaOf α) (Lean.toJson default)
      encodeField := fun v =>
        if v == default then
          none
        else
          some (name, Lean.toJson v)
      decodeField := fun j =>
        if j.isNull then
          return default
        else
          Lean.fromJson? (α := α) j }

end Param

declare_syntax_cat paramKey
syntax ident : paramKey
syntax str : paramKey

declare_syntax_cat paramSpec
syntax paramKey ":" term : paramSpec
syntax paramKey "?:" term : paramSpec

syntax "params% " "{" paramSpec,* "}" : term
syntax "schema% " "{" paramSpec,* "}" : term

private def keyString : TSyntax `paramKey → MacroM String
  | `(paramKey| $k:ident) => pure k.getId.toString
  | `(paramKey| $k:str) => pure k.getString
  | _ => Macro.throwUnsupported

macro_rules
  | `(params% { $[$ps:paramSpec],* }) => do
      let items ← ps.mapM fun p => do
        match p with
        | `(paramSpec| $k:paramKey : $t) => do
            let keyStr ← keyString k
            let isOpt := keyStr.endsWith "?"
            let nameStr := if isOpt then keyStr.dropRight 1 else keyStr
            let keyTerm := quote nameStr
            if isOpt then
              `(Param.opt $keyTerm $t)
            else
              `(Param.req $keyTerm $t)
        | `(paramSpec| $k:paramKey ?: $t) => do
            let keyStr ← keyString k
            let nameStr := if keyStr.endsWith "?" then keyStr.dropRight 1 else keyStr
            let keyTerm := quote nameStr
            `(Param.opt $keyTerm $t)
        | _ => Macro.throwUnsupported
      `([$[$items],*])

macro_rules
  | `(schema% { $[$ps:paramSpec],* }) => `(paramsSchema (params% { $[$ps],* }))

abbrev ArgsOf (ps : List Param) : Type :=
  match ps with
  | [] => PUnit
  | p :: rest => p.ty × ArgsOf rest

namespace Args

  def nil : ArgsOf [] :=
    PUnit.unit

  def cons {p : Param} {ps : List Param} (a : p.ty) (rest : ArgsOf ps) : ArgsOf (p :: ps) :=
    (a, rest)

end Args

private def encodeArgsFields : (ps : List Param) → ArgsOf ps → List (String × Json)
  | [], _ => []
  | p :: ps, (a, rest) =>
      let tail := encodeArgsFields ps rest
      match p.encodeField a with
      | none => tail
      | some field => field :: tail

/-- Encode arguments into a JSON object for OpenAI tool calls. -/
def encodeArgs (ps : List Param) (args : ArgsOf ps) : Json :=
  Json.mkObj (encodeArgsFields ps args)

private def decodeArgsObj : (ps : List Param) → Std.TreeMap.Raw String Json compare → Except String (ArgsOf ps)
  | [], _ => return PUnit.unit
  | p :: ps, obj => do
      let v : Json ←
        match obj.get? p.name with
        | some v => pure v
        | none =>
            if p.required then
              throw s!"required property missing: {p.name}"
            else
              pure Json.null
      let head ← p.decodeField v
      let tail ← decodeArgsObj ps obj
      return (head, tail)

/-- Decode arguments from a JSON object into the typed argument tuple. -/
def decodeArgs (ps : List Param) (j : Json) : Except String (ArgsOf ps) := do
  let obj ← j.getObj?
  decodeArgsObj ps obj

/-- Build the JSON Schema for a parameter object. -/
def paramsSchema (ps : List Param) : Json :=
  let props := Json.mkObj (ps.map fun p => (p.name, p.schema))
  let required := ps.foldr (fun p acc => if p.required then p.name :: acc else acc) []
  json% {
    type: "object",
    properties: $(props),
    required: $(required),
    additionalProperties: false
  }

/-- Build a JSON schema for a record-like object with required/optional fields. -/
def objectSchema (ps : List Param) : Json :=
  paramsSchema ps

/-- Encode a record-like object using the field list. -/
def encodeObject (ps : List Param) (args : ArgsOf ps) : Json :=
  encodeArgs ps args

/-- Decode a record-like object using the field list. -/
def decodeObject (ps : List Param) (j : Json) : Except String (ArgsOf ps) :=
  decodeArgs ps j

structure ToolDef where
  name : String
  description : String := ""
  params : List Param

/-- OpenAI `tools` entry for a function. -/
def toolSchema (defn : ToolDef) : Json :=
  json% {
    type: "function",
    "function": {
      name: $(defn.name),
      description: $(defn.description),
      parameters: $(paramsSchema defn.params)
    }
  }

/-- OpenAI-style tool call payload (name + arguments object). -/
def toolCall (defn : ToolDef) (args : ArgsOf defn.params) : Json :=
  json% {
    name: $(defn.name),
    "arguments": $(encodeArgs defn.params args)
  }

structure Tool where
  defn : ToolDef
  handle : ArgsOf defn.params → IO Json

def Tool.ofDef (d : ToolDef) (handle : ArgsOf d.params → IO Json) : Tool :=
  { defn := d, handle := handle }

def Tool.schema (t : Tool) : Json :=
  toolSchema t.defn

def Tool.callJson (t : Tool) (args : ArgsOf t.defn.params) : Json :=
  toolCall t.defn args

def toolsSchema (tools : List ToolDef) : Json :=
  Json.arr (tools.toArray.map toolSchema)

def toolsSchemaRun (tools : List Tool) : Json :=
  toolsSchema (tools.map (·.defn))

def Tool.call (t : Tool) (args : Json) : Except String (IO Json) := do
  let decoded ← decodeArgs t.defn.params args
  return t.handle decoded

def dispatch (tools : List Tool) (name : String) (args : Json) : Except String (IO Json) := do
  let some tool := tools.find? (fun t => t.defn.name == name)
    | throw s!"unknown tool: {name}"
  tool.call args

syntax "tool% " ident (str)? "{" paramSpec,* "}" : term
syntax "tool! " ident (str)? "{" paramSpec,* "}" "=>" term : term

macro_rules
  | `(tool% $name:ident { $[$ps:paramSpec],* }) => do
      let nameStr := quote name.getId.toString
      `(by
        let ps := params% { $[$ps],* }
        exact { name := $nameStr, params := ps })
  | `(tool% $name:ident $desc:str { $[$ps:paramSpec],* }) => do
      let nameStr := quote name.getId.toString
      `(by
        let ps := params% { $[$ps],* }
        exact { name := $nameStr, description := $desc, params := ps })
  | `(tool! $name:ident { $[$ps:paramSpec],* } => $handler) => do
      `(by
        let defn := (tool% $name { $[$ps],* })
        have h : ArgsOf defn.params → IO Json := $handler
        exact { defn := defn, handle := h })
  | `(tool! $name:ident $desc:str { $[$ps:paramSpec],* } => $handler) => do
      `(by
        let defn := (tool% $name $desc { $[$ps],* })
        have h : ArgsOf defn.params → IO Json := $handler
        exact { defn := defn, handle := h })

end DepFunCall
