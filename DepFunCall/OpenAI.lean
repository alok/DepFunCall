import Lean.Data.Json
import Std.Data.TreeMap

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

end Param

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

structure ToolSpec (ps : List Param) where
  name : String
  description : String := ""

/-- OpenAI `tools` entry for a function. -/
def toolSchema (spec : ToolSpec ps) : Json :=
  json% {
    type: "function",
    "function": {
      name: $(spec.name),
      description: $(spec.description),
      parameters: $(paramsSchema ps)
    }
  }

/-- OpenAI-style tool call payload (name + arguments object). -/
def toolCall (spec : ToolSpec ps) (args : ArgsOf ps) : Json :=
  json% {
    name: $(spec.name),
    "arguments": $(encodeArgs ps args)
  }

end DepFunCall
