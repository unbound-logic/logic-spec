import ULFormal
import Lean.Data.Json

/-!
# `wfs`: the well-founded model of a ground program read from standard input

Reads a finite ground normal program as JSON on standard input,

    {"rules": [{"head": "p", "pos": ["q"], "neg": ["r"]}, ...]}

where atoms are strings and `pos` and `neg` default to `[]`, and prints its well-founded model,
computed by `ULFormal.wfs`, the function that `ULFormal.MT1` proves correct:

    {"false": [...], "true": [...], "undefined": [...]}

Each list holds atoms of the program, sorted and without repetition; an atom that occurs nowhere in
the program is false. Malformed input is reported on standard error with exit code 1. This is the
Lean side of the three-way comparison with the TypeScript oracle and kernel, which runs it on the
oracle's ground programs (test/formal/lean-wfs.ts).
-/

open Lean ULFormal

/-- The value of field `k` of `j` as a list of strings, `[]` when the field is absent. -/
def optList (j : Json) (k : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .ok v => fromJson? v
  | .error _ => pure []

def parseRule (j : Json) : Except String (Rule String) := do
  let head ← j.getObjValAs? String "head"
  let pos ← optList j "pos"
  let neg ← optList j "neg"
  return ⟨head, pos, neg⟩

def parseProgram (j : Json) : Except String (Program String) := do
  let rules ← j.getObjValAs? (Array Json) "rules"
  rules.toList.mapM parseRule

/-- The atoms that occur in `P`, sorted and without repetition. -/
def atomsOf (P : Program String) : List String :=
  (P.flatMap fun r => r.head :: (r.pos ++ r.neg)).eraseDups.mergeSort fun a b => decide (a < b)

def render (P : Program String) : Json :=
  let w := wfs P
  let atoms := atomsOf P
  let pick (v : TruthValue) : Json := toJson (atoms.filter fun a => classify w a == v)
  Json.mkObj [("true", pick .tt), ("false", pick .ff), ("undefined", pick .undef)]

partial def readAll (s : IO.FS.Stream) (acc : String) : IO String := do
  let line ← s.getLine
  if line.isEmpty then return acc else readAll s (acc ++ line)

def main : IO UInt32 := do
  let input ← readAll (← IO.getStdin) ""
  match Json.parse input >>= parseProgram with
  | .ok P =>
    IO.println (render P).compress
    return 0
  | .error e =>
    IO.eprintln s!"wfs: {e}"
    return 1
