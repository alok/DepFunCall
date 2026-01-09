import DepFunCall

open DepFunCall
open Lean

def sumParams : List Param :=
  params% { xs: Array Nat, normalize? : Bool }

def sumTool : ToolSpec sumParams :=
  { name := "sum", description := "Sum an array of natural numbers." }

def sumArgs : ArgsOf sumParams :=
  (#[1, 2, 3, 4], (some true, PUnit.unit))

def statsParams : List Param :=
  params% { xs: Array Nat, tag? : String }

def statsArgs : ArgsOf statsParams :=
  (#[10, 20, 30], (some "train", PUnit.unit))

def sumHandler (args : ArgsOf sumParams) : IO Json := do
  let (xs, (_, _)) := args
  let total := xs.foldl (init := 0) (fun acc x => acc + x)
  return json% { total: $(total) }

def sumToolRuntime : Tool :=
  { params := sumParams, spec := sumTool, handle := sumHandler }

def toolList : List Tool :=
  [sumToolRuntime]

def main : IO Unit := do
  IO.println s!"Tool schema: {toolSchema sumTool}"
  IO.println s!"Tool call: {toolCall sumTool sumArgs}"
  IO.println s!"Object schema: {objectSchema statsParams}"
  let statsJson := encodeObject statsParams statsArgs
  IO.println s!"Object json: {statsJson}"
  match decodeObject statsParams statsJson with
  | .ok _ => IO.println "Object decoded: ok"
  | .error err => IO.println s!"Object decoded error: {err}"
  IO.println s!"Tools schema: {toolsSchema toolList}"
  let argsJson := encodeArgs sumParams sumArgs
  match dispatch toolList "sum" argsJson with
  | .ok run => IO.println s!"Dispatch result: {← run}"
  | .error err => IO.println s!"Dispatch error: {err}"
