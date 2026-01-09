import DepFunCall

open DepFunCall
open Lean

def statsParams : List Param :=
  params% { xs: Array Nat, tag? : String }

def statsArgs : ArgsOf statsParams :=
  (#[10, 20, 30], (some "train", PUnit.unit))

def sumDef : ToolDef :=
  tool% sum "Sum an array of natural numbers."
    { xs: Array Nat, normalize? : Bool }

def sumTool : Tool :=
  Tool.ofDef sumDef fun args => do
    let (xs, (_, _)) := args
    let total := xs.foldl (init := 0) (fun acc x => acc + x)
    return json% { total: $(total) }

def sumArgs : ArgsOf sumDef.params :=
  (#[1, 2, 3, 4], (some true, PUnit.unit))

def toolList : List Tool :=
  [sumTool]

def main : IO Unit := do
  IO.println s!"Tool schema: {sumTool.schema}"
  IO.println s!"Tool call: {sumTool.callJson sumArgs}"
  IO.println s!"Object schema: {objectSchema statsParams}"
  let statsJson := encodeObject statsParams statsArgs
  IO.println s!"Object json: {statsJson}"
  match decodeObject statsParams statsJson with
  | .ok _ => IO.println "Object decoded: ok"
  | .error err => IO.println s!"Object decoded error: {err}"
  IO.println s!"Tools schema: {toolsSchemaRun toolList}"
  let argsJson := encodeArgs sumDef.params sumArgs
  match dispatch toolList "sum" argsJson with
  | .ok run => IO.println s!"Dispatch result: {← run}"
  | .error err => IO.println s!"Dispatch error: {err}"
