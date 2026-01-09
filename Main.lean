import DepFunCall

open DepFunCall
open Lean

def sumParams : List Param :=
  [Param.req "xs" (Array Nat), Param.opt "normalize" Bool]

def sumTool : ToolSpec sumParams :=
  { name := "sum", description := "Sum an array of natural numbers." }

def sumArgs : ArgsOf sumParams :=
  (#[1, 2, 3, 4], (some true, PUnit.unit))

def statsParams : List Param :=
  [Param.req "xs" (Array Nat), Param.opt "tag" String]

def statsArgs : ArgsOf statsParams :=
  (#[10, 20, 30], (some "train", PUnit.unit))

def main : IO Unit := do
  IO.println s!"Tool schema: {toolSchema sumTool}"
  IO.println s!"Tool call: {toolCall sumTool sumArgs}"
  IO.println s!"Object schema: {objectSchema statsParams}"
  let statsJson := encodeObject statsParams statsArgs
  IO.println s!"Object json: {statsJson}"
  match decodeObject statsParams statsJson with
  | .ok _ => IO.println "Object decoded: ok"
  | .error err => IO.println s!"Object decoded error: {err}"
