import ULFormal
import Lean.Data.Json
import Std.Data.HashSet

/-!
# `pieval`: `Π(Σ)` of an inquiry state read from standard input

Reads an inquiry state `Σ` and queried items `Q` as JSON on standard input, builds `Π(Σ)` with the
checked entry point `ULFormal.Pi.evalPi`, computes its well-founded model with `ULFormal.wfs`, the
function `ULFormal.MT1` proves correct, and prints the value of every atom of every slot of
`𝔅(Σ) × U(Σ, Q)`. This is the Lean side of the three-way comparison with the TypeScript oracle and
kernel (test/formal/lean-pi.ts).

Input:

    {"algebra": {"bounds": [B…], "bot": "⊥_B", "declared": [D…],
                 "refines": [[B', D]…],                 every pair with B' ∈ bounds, B' ⊑ D
                 "meets": [{"left", "right", "kind", "meet"?}…],   every pair of bounds
                 "handles": [{"boundary", "handles": […]}…],
                 "native": [{"boundary", "relations": […]}…],
                 "covers": [{"boundary", "cells": [[B…]…]}…],
                 "witnessed"?: [{"boundary", "cells": [B…]}…]},  the covers judged witnessed
     "observations": [{"boundary", "polarity", "item", "id"?}…],     id: the baseId's number
     "incompatibilities": [{"boundary", "left", "right"}…], "collapses": [{"boundary", "item"}…],
     "closedDomains": […], "closedSlots"?: [[D, item]…],
     "history": [item…], "queries": [item…], "maxRules": n?,
     "historyOn"?: [{"boundary", "item"}…], "targets"?: [B…],
     "theorems"?: [{"boundary", "polarity", "item", "bases": [observation…],
                    "grounds": [{"boundary", "polarity", "item"}…],
                    "covers": [{"boundary", "cells": [B…]}…],
                    "own"?: [{"boundary", "polarity", "item",
                              "over"?: {"variable", "domain"}}…]}…],
     "reflections"?: [value…],
     "refinements"?: [request…],
     "refine"?: {"request"?: request, "recordLinks"?: [[link…]…], "requestLinks"?: [link…],
                 "gates"?: [gate…], "requestGate"?: gate}}

with `value` = `{"polarity", "item"}`, `request` =
`{"from", "to", "universal", "target", "criterion", "variable"}` and, in
`algebra`, an optional `"contingent": [{"boundary", "handles": […]}…]`, the handles contingent in
each declared boundary (`BoundaryAlgebra.contingent`; none when absent), and an optional
`"parents": [{"boundary", "parents": [B…]}…]`, the parents each was declared with
(`BoundaryAlgebra.parents`; none when absent), and with `link` =
`{"literal": {"polarity", "kind", "name"?}, "item"}`, a pair of `State.reflectionLinks`: a reflection item
of a stage that has closed, and a signed literal that touched there what the item judges. The `kind` of a
literal is `relation`, `congruence` (its `name` a boundary), `bottom`, `quotedRelation`, `quotedBottom`
or `reference`.

An observation without `id` takes its position. `witnessed` answers item 5's judgment of a cover
(`BoundaryAlgebra.witnessed`), in any order of cells, for every cover in `covers` and every cover a
theorem names; a cover it does not list is not witnessed, and `evalPi` refuses a state with a cover
in `covers` it does not list (`unwitnessedCover`). `reflections` gives the value of each stage-indexed reflection
item (`State.reflections`), as the kernel computes it from its archived stages. `closedSlots` gives
the slot closures `CloseSlot(D, u)` (`State.slotClosed`), each a pair of the domain and the item;
none when absent.

`history` holds the items of retracted observations and of withdrawn incompatibilities and collapses,
and none that a theorem alone tracks. `historyOn` gives the boundary of each of them
(`State.historyOn`); an act in force may stand there too. `targets` lists the boundaries declared as
refinement targets (`State.targets`). `own` lists what the proof of a theorem introduces
(`RecordedTheorem.own`), as the kernel's `introducedGrounds` does: a reflection or an identity with its
boundary, and with `over` the identity of a variable over a domain, whose `item` names the variable on
both sides. Only the check of a refinement reads these three.

Items are written as `src/syntax.ts` writes them, with named variables. A handle position whose
name is the variable of an enclosing quantifier (the innermost, if several) is that variable; any
other is a handle. The items are read into the locally nameless items of `ULFormal.Pi.Item`, where
a quantifier keeps no name.

Output, one line:
`{"ok": {"boundaries": [B…], "universe": [item…], "rules": n, "values": [s…], "laws": {…},
"theorems": [{"inForce", "chained", "live"}…]}}`,
where `values` has one string per slot, boundary-major in the order of `boundaries` and `universe`,
of six letters `t`, `f` or `u` for `rec(B, +, A)`, `rec(B, -, A)`, `live(B, +, A)`, `live(B, -, A)`,
`coll(B, A)` and `obs(B, A)`; the items of `universe` are locally nameless, a bound position written
`{"bound": i}` (de Bruijn index) and a quantifier without its variable. `laws` gives the result of
each check of `ULFormal.Pi.BoundaryAlgebra.lawsB` on the algebra: the laws of items 4 and 5 that
the theorems take as hypotheses, each check proved to imply its law. `theorems` has one entry per
recorded theorem, in input order: whether it is in force (`RecordedTheorem.inForce`), whether it is
chained (`RecordedTheorem.chained`, true of every theorem of a state `evalPi` accepts), and whether
the record it supplies is `Live` (`ULFormal.Pi.ThmLive`): it is in force, its conclusion and
premises lie in `𝔅(Σ) × U(Σ, Q)` as `pi_thm_liveRule_mem` asks, so that its Theorem rule is a rule
of `Π(Σ)`, every premise's `live` atom is true and `obs` on its slot is false. Or
`{"error": {"kind", "message", "cuts"?}}` when `evalPi` reports an error, or
`{"skipped": {"reason": "rules", "rules": n, "limit": m}}` when `Π(Σ)` has more rules than
`maxRules`. Malformed input is reported on standard error with exit code 1.

With `refine`, `pieval` reads the admitted refinements `refinements` into `State.refinements` and
prints instead `{"refine": {"obligations": [obligation…], "unread": [entry…], "standing": [entry…],
"provenance": [slot…], "request"?: {…}}}`: the revision obligations of `Σ` (`refinementObligations`),
each `{"from", "to", "handle", "instance"}`; the records whose obligations cannot be read
(`State.keptOf`), in record order, and the standing obligations of `Σ` (`standingObligations`),
each `{"from", "to", "verdict", "reason"}` as the request's below; for each record, in record order,
the narrowing provenance of its slot (`narrowingProvenance`), `{"boundary", "item", "entries"}`,
each entry `{"from", "to", "verdict", "reason", "owed"}` with `admitted` for a record that stands
and `owed` the handles it owes a revision on, none for a record in `unread`; and for
the request, the `M1 + M2` check of `ULFormal.Pi.Refine` on `Σ`: `verdict` (`m1m2Verdict`),
`reason` (the constructor of `m1m2Refusal`, or `admitted`), `foreign` and `contingent` (the flags
of `namesHandle`), `statusBefore` (the status of the universal on `from` in the values of `Π(Σ)` for
the query `[universal]`, or null on an error of `evalPi`) and, when admitted, `after`: for
`Σ' = State.refine Σ request`, `U(Σ', ∅)` as `universe`, the status of the universal on `from` for
the query `[universal]`, and `obligations` and `unread` of `Σ'`. A criterion is read with its
`variable` as the variable of an enclosing quantifier, so that no occurrence of it is a handle.

What a closed stage reads there depends on the items that a request queries, so the kernel computes
`State.reflectionLinks` for one request at a time: `recordLinks` gives the list of each record, in the
order of `refinements`, and `requestLinks` that of the request, each empty when absent. The check of a
record or of the request is made on `Σ` with its own list.

What the gate reads beside `Σ` (`ULFormal.Pi.Gate`, CORE-23) depends on the request as well: `gates`
gives it for each record, in the order of `refinements`, and `requestGate` for the request. With
either, every record and the request have one. With neither, each check reads the default of
`State.gate`: the registry and the values of `Σ`, no boundary left out. A gate is

    {"without": algebra, "loose": {"covers": […], "witnessed": […]},
     "settling": [value…], "speaking": [value…], "contesting": [value…],
     "unclosed": [item…], "failed": [item…]}

with every key present. `without` is the registry without the targets that the check leaves out, in the
form of `algebra` over the boundaries that remain. `loose` holds, in the form of the two keys of
`algebra`, the covers of every boundary of `bounds` in the reading where a cover stands that only a
target, or nothing, refutes. The three lists of values are those that may settle, speak and contest, a
value being in each list it has a right to. `unclosed` lists the reflections on a stage that no act of
the evidence has closed, `failed` those on a stage without an evaluation.

With `definitions`, `pieval` reads no state: `{"definitions": [{"defs": [{"name", "level", "body"}…],
"external"?: [[name, level]…]}…]}` gives definition systems, and it prints
`{"definitions": [result…]}` with, per system, the formation check `ULFormal.Pi.Defs.checkDefs`:
`{"ok": true, "minLevel": n}` or `{"ok": false, "violation": label}`, `label` the kernel's name of
the refusal. Levels are natural numbers; any other level is malformed input.

With `derivations`, `pieval` reads no state: `{"derivations": [{"env", "proof", "modes"}…]}` gives
derivations of the proof checker (MT-8a). `proof` is a `ProofNode` of `src/deduction.ts`; `modes`
lists `UL-Core`, `UL-Minimal` or `UL-Intuitionistic`; `env` is the `ULFormal.ND.Env` of the
derivation, the kernel's answers on the names it uses:
`{"declared": [B…], "refines": [[B, D]…], "meets": [{"left", "right", "kind", "meet"?}…],
"witnessed": [{"boundary", "cells"}…], "admissible": [[D, h]…], "native": [[B, r]…],
"handles": [h…], "stateHandles": [h…], "live": [{"boundary", "polarity", "item", "bases"}…],
"reflections": [{"item", "value"}…], "monotone", "collisionFree"}`, a reflection's value being
`"+"`, `"-"`, `"undetermined"` or `{"refused": violation}`. A pair, cover or name not listed fails,
a meet not listed is unknown. It prints `{"derivations": [[{"verify", "admit"}…]…]}`, per mode the
result of `ULFormal.ND.verify` and `ULFormal.ND.admitDerivation`: `{"ok": {"boundary", "polarity",
"item", "ids", "grounds", "covers"}}` or `{"error": violation}`, `violation` the kernel's name of
the refusal.
-/

open Lean ULFormal ULFormal.Pi

deriving instance Hashable for ULFormal.Pi.Pol
deriving instance Hashable for ULFormal.Pi.Term
deriving instance Hashable for ULFormal.Pi.QKind
deriving instance Hashable for ULFormal.Pi.Judgment
deriving instance Hashable for ULFormal.Pi.Item
deriving instance Hashable for ULFormal.Pi.PiAtom

/-! ## Reading -/

/-- The position of `x` in `l`, the first if several. -/
def indexIn (x : String) : List String → Option Nat
  | [] => none
  | y :: l => if x = y then some 0 else (indexIn x l).map (· + 1)

/-- A handle position: the variable of the enclosing quantifier `i` levels out, or a handle. -/
def readTerm (bound : List String) (h : String) : Term String :=
  match indexIn h bound with
  | some i => .bvar i
  | none => .fvar h

def readPol : String → Except String Pol
  | "+" => pure .pos
  | "-" => pure .neg
  | p => throw s!"unknown polarity {p}"

def optField (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

/-- Reads an item of `src/syntax.ts` under the variables `bound`, innermost first. -/
partial def readItem (bound : List String) (j : Json) : Except String (Item String) := do
  match ← j.getObjValAs? String "kind" with
  | "atom" =>
    let roles ← j.getObjValAs? (Array Json) "roles"
    let roles ← roles.toList.mapM fun r => do
      return ((← r.getObjValAs? String "role"), readTerm bound (← r.getObjValAs? String "handle"))
    return .atom (← j.getObjValAs? String "relation") roles
  | "bottom" => return .bot
  | "equiv" =>
    return .equiv (← j.getObjValAs? String "boundary")
      (readTerm bound (← j.getObjValAs? String "left")) (readTerm bound (← j.getObjValAs? String "right"))
  | "flip" => return .flip (← readItem bound (← j.getObjVal? "inner"))
  | "and" => return .and (← readItem bound (← j.getObjVal? "left")) (← readItem bound (← j.getObjVal? "right"))
  | "or" => return .or (← readItem bound (← j.getObjVal? "left")) (← readItem bound (← j.getObjVal? "right"))
  | "implies" =>
    return .imp (← readItem bound (← j.getObjVal? "antecedent")) (← readItem bound (← j.getObjVal? "consequent"))
  | "forall" | "exists" =>
    let k : QKind := if (← j.getObjValAs? String "kind") = "forall" then .all else .ex
    let inner := (← j.getObjValAs? String "variable") :: bound
    let d ← j.getObjValAs? String "domain"
    let body ← readItem inner (← j.getObjVal? "body")
    match optField j "domainConstraint" with
    | some c => return .quantC k d body (← readItem inner c)
    | none => return .quant k d body
  | "refl" =>
    let stage ← match optField j "targetStage" with
      | some s => some <$> fromJson? s
      | none => pure none
    -- A status reflection asserts a status, not a polarity: its polarity is not read, as
    -- `itemKey` leaves it out.
    let judgment ← match optField j "targetStatus" with
      | some s => Judgment.status <$> fromJson? s
      | none => Judgment.pol <$> readPol (← j.getObjValAs? String "targetPolarity")
    return .refl (← j.getObjValAs? Nat "reflectedLevel") stage (← j.getObjValAs? String "targetBoundary")
      judgment (← readItem bound (← j.getObjVal? "targetItem"))
  | "ref" => return .ref (← j.getObjValAs? String "name")
  | k => throw s!"unknown item kind {k}"

def readItems (j : Json) (k : String) : Except String (List (Item String)) := do
  match optField j k with
  | some v => (← fromJson? (α := Array Json) v).toList.mapM (readItem [])
  | none => pure []

def readMeet (j : Json) : Except String (String × String × MeetStatus String) := do
  let left ← j.getObjValAs? String "left"
  let right ← j.getObjValAs? String "right"
  let status ← match ← j.getObjValAs? String "kind" with
    | "overlap" => MeetStatus.overlap <$> j.getObjValAs? String "meet"
    | "disjoint" => pure .disjoint
    | "unknown" => pure .unknown
    | "ambiguous" => pure .ambiguous
    | k => throw s!"unknown meet kind {k}"
  return (left, right, status)

/-- A table `[{"boundary": B, field: v}…]` as an association list. -/
def readTable {α : Type} [FromJson α] (j : Json) (k field : String) : Except String (List (String × α)) := do
  (← j.getObjValAs? (Array Json) k).toList.mapM fun e => do
    return ((← e.getObjValAs? String "boundary"), (← e.getObjValAs? α field))

def lookup {α : Type} (t : List (String × α)) (b : String) (default : α) : α :=
  match t.find? (·.1 == b) with
  | some e => e.2
  | none => default

/-- The judgment of witnessed covers that the table `witnessed` gives, in any order of cells. -/
def readWitnessed (j : Json) : Except String (String → List String → Bool) := do
  let witnessed ← readTable (α := List String) j "witnessed" "cells"
  return fun b cells => witnessed.any fun w => w.1 == b && subB w.2 cells && subB cells w.2

def readAlgebra (j : Json) : Except String (BoundaryAlgebra String) := do
  let bounds ← j.getObjValAs? (List String) "bounds"
  let declared ← j.getObjValAs? (List String) "declared"
  let refines ← j.getObjValAs? (List (String × String)) "refines"
  let meets ← (← j.getObjValAs? (Array Json) "meets").toList.mapM readMeet
  let handles ← readTable (α := List String) j "handles" "handles"
  let native ← readTable (α := List String) j "native" "relations"
  let covers ← readTable (α := List (List String)) j "covers" "cells"
  let witnessed ← match optField j "witnessed" with
    | some _ => readWitnessed j
    | none => pure fun _ _ => false
  let parents : List (String × List String) ← match optField j "parents" with
    | some _ => readTable (α := List String) j "parents" "parents"
    | none => pure []
  let contingent : List (String × List String) ← match optField j "contingent" with
    | some _ => readTable (α := List String) j "contingent" "handles"
    | none => pure []
  for b1 in bounds do
    for b2 in bounds do
      unless meets.any (fun m => m.1 == b1 && m.2.1 == b2) do
        throw s!"no meet given for {b1} and {b2}"
  for d in declared do
    unless handles.any (·.1 == d) do throw s!"no handles given for {d}"
  return {
    bounds := bounds
    bot := ← j.getObjValAs? String "bot"
    declared := fun d => memB d declared
    refines := fun b' b => memB (b', b) refines
    meet := fun b1 b2 =>
      match meets.find? (fun m => m.1 == b1 && m.2.1 == b2) with
      | some m => m.2.2
      | none => .unknown
    handles := fun d => lookup handles d []
    native := fun d rel => memB rel (lookup native d [])
    covers := fun b => lookup covers b []
    witnessed := witnessed
    contingent := fun b h => memB h (lookup contingent b [])
    parents := fun b => lookup parents b []
  }

/-- An observation; without `id`, it takes `dflt`. -/
def readObservation (dflt : Nat) (o : Json) : Except String (Observation String) := do
  let id : Nat ← match optField o "id" with
    | some v => fromJson? v
    | none => pure dflt
  return ⟨← o.getObjValAs? String "boundary", ← readPol (← o.getObjValAs? String "polarity"),
    ← readItem [] (← o.getObjVal? "item"), id⟩

def readGround (g : Json) : Except String (Ground String) := do
  return ⟨← g.getObjValAs? String "boundary", ← readPol (← g.getObjValAs? String "polarity"),
    ← readItem [] (← g.getObjVal? "item")⟩

/-- What a proof introduces: a ground or, with `over`, the identity of a variable over a domain. -/
def readIntroduced (j : Json) : Except String (Introduced String) := do
  let g ← readGround j
  match optField j "over" with
  | none => return .ground g
  | some o =>
    let x ← o.getObjValAs? String "variable"
    unless decide (g.p = .pos) && decide (g.item = .equiv g.b (.fvar x) (.fvar x)) do
      throw s!"own: an entry over the variable {x} is its identity on the boundary of the entry"
    return .over g.b (← o.getObjValAs? String "domain")

/-- A recorded theorem. -/
def readTheorem (t : Json) : Except String (RecordedTheorem String) := do
  let bases ← (← t.getObjValAs? (Array Json) "bases").toList.mapM (readObservation 0)
  let grounds ← (← t.getObjValAs? (Array Json) "grounds").toList.mapM readGround
  let covers ← readTable (α := List String) t "covers" "cells"
  let own ← match optField t "own" with
    | some v => (← fromJson? (α := Array Json) v).toList.mapM readIntroduced
    | none => pure []
  return ⟨← t.getObjValAs? String "boundary", ← readPol (← t.getObjValAs? String "polarity"),
    ← readItem [] (← t.getObjVal? "item"), bases, grounds, covers, own⟩

/-- A `RefineBoundary` request, its criterion read under its variable. -/
def readRequest (r : Json) : Except String (Refinement String) := do
  return ⟨← r.getObjValAs? String "from", ← r.getObjValAs? String "to",
    ← readItem [] (← r.getObjVal? "universal"), ← r.getObjValAs? String "target",
    ← readItem [← r.getObjValAs? String "variable"] (← r.getObjVal? "criterion")⟩

/-- A signed literal. -/
def readLiteral (j : Json) : Except String (Lit String) := do
  let atom : LitAtom String ← match ← j.getObjValAs? String "kind" with
    | "relation" => .rel <$> j.getObjValAs? String "name"
    | "congruence" => .eqv <$> j.getObjValAs? String "name"
    | "bottom" => pure .bot
    | "quotedRelation" => .qrel <$> j.getObjValAs? String "name"
    | "quotedBottom" => pure .qbot
    | "reference" => .ref <$> j.getObjValAs? String "name"
    | k => throw s!"unknown literal kind {k}"
  return (← readPol (← j.getObjValAs? String "polarity"), atom)

/-- A list for `State.reflectionLinks`, its items in canonical form, as the check compares them with
those of the universe. -/
def readLinks (j : Json) : Except String (List (Lit String × Item String)) := do
  (← fromJson? (α := Array Json) j).toList.mapM fun e => do
    return (← readLiteral (← e.getObjVal? "literal"), (← readItem [] (← e.getObjVal? "item")).canon)

/-- The values of reflections in the field `k`, their items in canonical form: the gate compares its
lists with `State.reflections`. -/
def readValues (j : Json) (k : String) : Except String (List (Pol × Item String)) := do
  (← j.getObjValAs? (Array Json) k).toList.mapM fun v => do
    return (← readPol (← v.getObjValAs? String "polarity"),
      (← readItem [] (← v.getObjVal? "item")).canon)

/-- What the gate reads beside `Σ` for one request (`Gate`), `A` the registry of `Σ`. Every key is
required, and the covers of every boundary, so that nothing is left out unnoticed. -/
def readGate (A : BoundaryAlgebra String) (j : Json) : Except String (Gate String) := do
  let loose ← j.getObjVal? "loose"
  let covers ← readTable (α := List (List String)) loose "covers" "cells"
  for b in A.bounds do
    unless covers.any (·.1 == b) do throw s!"loose: no covers given for {b}"
  let items (k : String) : Except String (List (Item String)) := do
    (← j.getObjValAs? (Array Json) k).toList.mapM fun a => Item.canon <$> readItem [] a
  return {
    without := ← readAlgebra (← j.getObjVal? "without")
    loose := { A with covers := fun b => lookup covers b [], witnessed := ← readWitnessed loose }
    settling := ← readValues j "settling"
    speaking := ← readValues j "speaking"
    contesting := ← readValues j "contesting"
    unclosed := ← items "unclosed"
    failed := ← items "failed"
  }

/-- `σ` with the gate of every record and of the request, as the fields `gates` and `requestGate` of
`mode` give them; with neither, `σ` as it is. Equal requests read one gate, the first. -/
def withGates (σ : State String) (request : Option (Refinement String)) (mode : Json) :
    Except String (State String) := do
  let gates ← match optField mode "gates" with
    | some v => some <$> (← fromJson? (α := Array Json) v).toList.mapM (readGate σ.alg)
    | none => pure none
  let requestGate ← match optField mode "requestGate" with
    | some v => some <$> readGate σ.alg v
    | none => pure none
  if gates.isNone && requestGate.isNone then return σ
  let gates := gates.getD []
  unless gates.length = σ.refinements.length do
    throw s!"{gates.length} gates given for {σ.refinements.length} refinements"
  unless requestGate.isSome = request.isSome do
    throw "a request and its gate come together when gates are given"
  let table := σ.refinements.zip gates ++ request.toList.zip requestGate.toList
  return { σ with gate := fun r =>
    match table.find? fun e => decide (e.1 = r) with
    | some e => e.2
    | none => σ.gate r }

def readState (j : Json) : Except String (State String × List (Item String)) := do
  let alg ← readAlgebra (← j.getObjVal? "algebra")
  let observations ← ((← j.getObjValAs? (Array Json) "observations").toList.zipIdx).mapM fun (o, i) =>
    readObservation i o
  let incompatibilities ← (← j.getObjValAs? (Array Json) "incompatibilities").toList.mapM fun c => do
    return (⟨← c.getObjValAs? String "boundary", ← readItem [] (← c.getObjVal? "left"),
      ← readItem [] (← c.getObjVal? "right")⟩ : Incompatibility String)
  let collapses ← (← j.getObjValAs? (Array Json) "collapses").toList.mapM fun c => do
    return (⟨← c.getObjValAs? String "boundary", ← readItem [] (← c.getObjVal? "item")⟩ :
      Collapse String)
  let closed ← j.getObjValAs? (List String) "closedDomains"
  let slotClosed : List (String × Item String) ← match optField j "closedSlots" with
    | some v => (← fromJson? (α := Array Json) v).toList.mapM fun p => do
        match (← fromJson? (α := Array Json) p).toList with
        | [d, it] => return (← d.getStr?, ← readItem [] it)
        | _ => throw "closedSlots: each entry is [domain, item]"
    | none => pure []
  let history ← readItems j "history"
  let queries ← readItems j "queries"
  let theorems ← match optField j "theorems" with
    | some v => (← fromJson? (α := Array Json) v).toList.mapM readTheorem
    | none => pure []
  let reflections ← match optField j "reflections" with
    | some _ => readValues j "reflections"
    | none => pure []
  let historyOn ← match optField j "historyOn" with
    | some v => (← fromJson? (α := Array Json) v).toList.mapM fun e => do
        return (← e.getObjValAs? String "boundary", ← readItem [] (← e.getObjVal? "item"))
    | none => pure []
  let targets ← match optField j "targets" with
    | some v => fromJson? v
    | none => pure []
  let refinements ← match optField j "refinements" with
    | some v => (← fromJson? (α := Array Json) v).toList.mapM readRequest
    | none => pure []
  let σ : State String :=
    { alg, observations, incompatibilities, collapses, closed, slotClosed, history, theorems,
      reflections, historyOn, targets }
  return ({ σ with refinements }, queries)

/-! ## Writing -/

def writePol : Pol → Json
  | .pos => "+"
  | .neg => "-"

def writeTerm : Term String → Json
  | .fvar h => Json.mkObj [("handle", h)]
  | .bvar i => Json.mkObj [("bound", i)]

/-- A locally nameless item in the shape of `src/syntax.ts`, without variable names. -/
partial def writeItem : Item String → Json
  | .atom rel roles =>
    Json.mkObj [("kind", "atom"), ("relation", rel), ("roles", Json.arr (roles.toArray.map fun r =>
      match r.2 with
      | .fvar h => Json.mkObj [("role", r.1), ("handle", h)]
      | .bvar i => Json.mkObj [("role", r.1), ("bound", i)]))]
  | .bot => Json.mkObj [("kind", "bottom")]
  | .equiv d l r => Json.mkObj [("kind", "equiv"), ("boundary", d), ("left", writeTerm l), ("right", writeTerm r)]
  | .flip a => Json.mkObj [("kind", "flip"), ("inner", writeItem a)]
  | .and a c => Json.mkObj [("kind", "and"), ("left", writeItem a), ("right", writeItem c)]
  | .or a c => Json.mkObj [("kind", "or"), ("left", writeItem a), ("right", writeItem c)]
  | .imp a c => Json.mkObj [("kind", "implies"), ("antecedent", writeItem a), ("consequent", writeItem c)]
  | .quant k d body =>
    Json.mkObj [("kind", if k = .all then "forall" else "exists"), ("domain", d), ("body", writeItem body)]
  | .quantC k d body δ =>
    Json.mkObj [("kind", if k = .all then "forall" else "exists"), ("domain", d), ("body", writeItem body),
      ("domainConstraint", writeItem δ)]
  | .refl lv st b j t =>
    let judgment : String × Json := match j with
      | .pol p => ("targetPolarity", writePol p)
      | .status s => ("targetStatus", toJson s)
    Json.mkObj (([("kind", toJson "refl"), ("reflectedLevel", toJson lv), ("targetBoundary", toJson b),
      judgment, ("targetItem", writeItem t)] : List (String × Json)) ++
      (st.toList.map fun n => ("targetStage", toJson n)))
  | .ref n => Json.mkObj [("kind", "ref"), ("name", n)]

def errorJson : PiError String → Json
  | .observationBoundary b => err "observationBoundary" s!"observation on {b}, outside 𝔅(Σ)"
  | .positiveBottom b => err "positiveBottom" s!"+⊥ observed on {b}"
  | .incompatibilityBoundary b => err "incompatibilityBoundary" s!"incompatibility on {b}, outside 𝔅(Σ)"
  | .collapseBoundary b => err "collapseBoundary" s!"collapse on {b}, outside 𝔅(Σ)"
  | .theoremBoundary b => err "theoremBoundary" s!"recorded theorem on {b}, outside 𝔅(Σ)"
  | .positiveBottomTheorem b => err "positiveBottomTheorem" s!"recorded theorem +⊥ on {b}"
  | .theoremCoverBoundary b => err "theoremCoverBoundary" s!"a recorded theorem names a cover with {b}, outside 𝔅(Σ)"
  | .unchainedTheorem b =>
    err "unchainedTheorem" s!"a recorded theorem on {b} has a premise its boundary moves do not reach"
  | .unwitnessedCover b => err "unwitnessedCover" s!"a cover listed for {b} is not judged witnessed"
  | .closedDomain d => err "closedDomain" s!"closure of {d}, not declared"
  | .slotDomain d => err "slotDomain" s!"slot closure over {d}, not declared"
  | .itemBoundary d => err "itemBoundary" s!"an item names {d}, not declared"
  | .notLocallyClosed a => err "notLocallyClosed" s!"an item is not closed: {(writeItem a).compress}"
  | .notConverged => err "notConverged" "U(Σ, Q) did not close within its bound"
  | .meetOutside b1 b2 m => err "meetOutside" s!"{b1} and {b2} overlap at {m}, outside 𝔅(Σ)"
  | .ambiguousMeet cuts =>
    Json.mkObj [("error", Json.mkObj [("kind", "ambiguousMeet"),
      ("message", s!"{cuts.length} Scoped Cut instances need an ambiguous meet"),
      ("cuts", Json.arr (cuts.toArray.map fun c =>
        Json.mkObj [("b1", c.b1), ("b2", c.b2), ("antecedent", writeItem c.ant),
          ("implication", writeItem c.imp)]))])]
where
  err (kind message : String) : Json := Json.mkObj [("error", Json.mkObj [("kind", kind), ("message", message)])]

/-- The model `wfs P`: its true atoms and its atoms that are not false. -/
structure Model where
  tru : Std.HashSet (PiAtom String)
  notFalse : Std.HashSet (PiAtom String)

def model (P : Program (PiAtom String)) : Model :=
  let w := wfs P
  ⟨Std.HashSet.ofList w.1, Std.HashSet.ofList w.2⟩

/-- The value of every atom of every slot, in the model `m`. -/
def slotValues (m : Model) (bounds : List String) (U : List (Item String)) : Array Json := Id.run do
  let tru := m.tru
  let notFalse := m.notFalse
  let letter (x : PiAtom String) : Char :=
    if tru.contains x then 't' else if notFalse.contains x then 'u' else 'f'
  let mut out : Array Json := #[]
  for b in bounds do
    for a in U do
      out := out.push (Json.str (String.ofList [letter (.record b .pos a), letter (.record b .neg a),
        letter (.live b .pos a), letter (.live b .neg a), letter (.coll b a), letter (.obs b a)]))
  return out

/-- Whether the record the recorded theorem `t` supplies is `Live` in the model `m` of `Π(Σ)`
(`ThmLive`), its Theorem rule a rule of `Π(Σ)` by the conditions of `pi_thm_liveRule_mem`. -/
def thmLive (σ : State String) (U U₀ : List (Item String)) (m : Model) (t : RecordedTheorem String) :
    Bool :=
  t.inForce σ && memB t.b σ.alg.bounds && memB t.item.canon U &&
    t.prems.all (Prem.inRange σ.alg.bounds U) &&
    (!memB t.item.canon U₀ || t.prems.all fun pr => memB pr.a U₀) &&
    t.prems.all (fun pr => m.tru.contains pr.liveAtom) && !m.notFalse.contains (.obs t.b t.item.canon)

def statusJson : LocalStatus → Json
  | .grounded => "Grounded"
  | .excluded => "Excluded"
  | .collision => "Collision"
  | .open_ => "Open"

def verdictJson : Verdict → Json
  | .admitted => "admitted"
  | .notSubBoundary => "notSubBoundary"
  | .outsideDomains => "outsideDomains"
  | .undeclaredBoundary => "undeclaredBoundary"
  | .targetAbsent => "targetAbsent"
  | .emptyExcision => "emptyExcision"
  | .outOfSort => "outOfSort"
  | .notRefuted => "notRefuted"
  | .circular => "circular"
  | .foreignHandle => "foreignHandle"
  | .contingentExcision => "contingentExcision"
  | .unwitnessedProxy => "unwitnessedProxy"
  | .unboundCriterion => "unboundCriterion"
  | .linkNotClosed => "linkNotClosed"
  | .targetParents => "targetParents"
  | .evalError => "evalError"

def reasonJson : Option (Refusal String) → Json
  | none => "admitted"
  | some .notSubBoundary => "notSubBoundary"
  | some .outsideDomains => "outsideDomains"
  | some .undeclaredBoundary => "undeclaredBoundary"
  | some .targetAbsent => "targetAbsent"
  | some .emptyExcision => "emptyExcision"
  | some .outOfSort => "outOfSort"
  | some (.notRefuted _) => "notRefuted"
  | some .circularDirect => "circularDirect"
  | some .circularLink => "circularLink"
  | some .linkNotClosed => "linkNotClosed"
  | some (.namesHandle _ _) => "namesHandle"
  | some .vacuousExcision => "vacuousExcision"
  | some .survivorExcluded => "survivorExcluded"
  | some .noWitness => "noWitness"
  | some (.unbound _) => "unbound"
  | some (.targetParents _) => "targetParents"
  | some (.failedStage _) => "failedStage"
  | some (.crossedMeet _ _) => "crossedMeet"
  | some (.evalError _) => "evalError"

/-- A record by its boundaries, with the verdict and the reason of its standing refusal, as
`requestJson` writes those of a check. -/
def standingEntryJson (r : Refinement String) (c : Option (Refusal String)) : List (String × Json) :=
  [("from", toJson r.src), ("to", toJson r.dst),
    ("verdict", verdictJson (match c with | none => .admitted | some e => e.verdict)),
    ("reason", reasonJson c)]

/-- `obligations`, the revision obligations of `σ` against its admitted refinements
(`refinementObligations`), and `unread`, the records whose obligations cannot be read, each with the
reason: `State.keptOf` of every record, read once. -/
def obligationsJson (σ : State String) : List (String × Json) :=
  let kept := σ.refinements.map fun r => (r, σ.keptOf r)
  let owed := kept.flatMap fun (r, k) => match k with
    | .ok vs => vs.map fun v => Json.mkObj [("from", toJson r.src), ("to", toJson r.dst),
        ("handle", toJson v), ("instance", writeItem (r.inst v))]
    | .error _ => []
  let unread := kept.filterMap fun (r, k) => match k with
    | .ok _ => none
    | .error e => some (Json.mkObj (standingEntryJson r (some e)))
  [("obligations", Json.arr owed.toArray), ("unread", Json.arr unread.toArray)]

/-- The states in which the records of `σ` are checked, `links` giving the `State.reflectionLinks` of each:
`σ` with the one list when all records share it, and otherwise one state for each record, which holds
that record alone. No check reads another record (`standingRefusal_eq`), so the results for the records,
put together in this order, are those of `σ`. -/
def recordStates (σ : State String) (links : List (List (Lit String × Item String))) :
    List (State String) :=
  let own := σ.refinements.zipIdx.map fun (r, i) => (r, links[i]?.getD [])
  match (own.map (·.2)).eraseDups with
  | [] => []
  | [ls] => [{ σ with reflectionLinks := ls }]
  | _ => own.map fun (r, ls) => { σ with refinements := [r], reflectionLinks := ls }

/-- The standing obligations of the states `σs` (`standingObligations`), in record order. -/
def standingJson (σs : List (State String)) : Json :=
  Json.arr ((σs.flatMap standingObligations).toArray.map fun (r, c) =>
    Json.mkObj (standingEntryJson r (some c)))

/-- For each record of the states `σs`, in record order, the narrowing provenance of its slot
(`narrowingProvenance`), each entry with the handles it owes a revision on. -/
def provenanceJson (σs : List (State String)) : Json :=
  Json.arr ((σs.flatMap (·.refinements)).toArray.map fun r =>
    Json.mkObj [("boundary", toJson r.provSlot.1), ("item", writeItem r.provSlot.2),
      ("entries", Json.arr ((σs.flatMap (narrowingProvenance · r.provSlot.1 r.provSlot.2)).toArray.map
        fun (r', c, vs) => Json.mkObj (standingEntryJson r' c ++ [("owed", toJson vs)])))])

/-- The check of the request `r` on `σ`, and what `State.refine` gives when it is admitted. -/
def requestJson (σ : State String) (r : Refinement String) : Json :=
  let refusal := m1m2Refusal σ r
  let verdict := match refusal with
    | none => Verdict.admitted
    | some e => e.verdict
  let (foreign, contingent) := match refusal with
    | some (.namesHandle f c) => (f, c)
    | _ => (false, false)
  let status (σ : State String) : Json :=
    match evalPi σ [r.universal] with
    | .ok P => statusJson (statusOf (wfs P) r.src r.universal.canon)
    | .error _ => Json.null
  let after : List (String × Json) := match refusal with
    | none =>
      let σ' := σ.refine r
      [("after", Json.mkObj ([("universe", Json.arr ((univ σ' []).toArray.map writeItem)),
        ("status", status σ')] ++ obligationsJson σ'))]
    | some _ => []
  Json.mkObj ([("verdict", verdictJson verdict), ("reason", reasonJson refusal),
    ("foreign", toJson foreign), ("contingent", toJson contingent),
    ("statusBefore", status σ)] ++ after)

/-! ## Definition systems -/

/-- A definition `{"name", "level", "body"}`. -/
def readDef (d : Json) : Except String (Defs.Def String) := do
  return ⟨← d.getObjValAs? String "name", ← d.getObjValAs? Nat "level",
    ← readItem [] (← d.getObjVal? "body")⟩

/-- The formation check of each system of `definitions`. -/
def runDefinitions (ds : Json) : Except String Json := do
  let out ← (← fromJson? (α := Array Json) ds).mapM fun sys => do
    let defs ← (← sys.getObjValAs? (Array Json) "defs").toList.mapM readDef
    let ext : List (String × Nat) ← match optField sys "external" with
      | some e => fromJson? e
      | none => pure []
    return match Defs.checkDefs ext defs with
      | .ok m => Json.mkObj [("ok", toJson true), ("minLevel", toJson m)]
      | .error v => Json.mkObj [("ok", toJson false), ("violation", toJson v.name)]
  return Json.mkObj [("definitions", Json.arr out)]

/-! ## Derivations (MT-8a) -/

/-- Every refusal of the checker model, in declaration order. -/
def allViolations : List ND.Violation :=
  [.invalidBoundary, .modePrecondition, .groundNotLive, .unknownAssumption, .shadowedAssumption,
    .typeMismatch, .disjointMeet, .unknownMeet, .unwitnessedCover, .eigenNotFresh, .eigenEscape,
    .inadmissibleTerm, .nonNativeRelation, .stratification, .exFalsoDisallowed, .modeOnlyRule,
    .openAssumptions, .unrecordableTheorem]

/-- The kernel's name of a refusal (`ProofViolation`). -/
def violationName : ND.Violation → String
  | .invalidBoundary => "invalid-boundary"
  | .modePrecondition => "mode-precondition"
  | .groundNotLive => "ground-not-live"
  | .unknownAssumption => "unknown-assumption"
  | .shadowedAssumption => "shadowed-assumption"
  | .typeMismatch => "type-mismatch"
  | .disjointMeet => "disjoint-meet"
  | .unknownMeet => "unknown-meet"
  | .unwitnessedCover => "unwitnessed-cover"
  | .eigenNotFresh => "eigenvariable-not-fresh"
  | .eigenEscape => "eigenvariable-escape"
  | .inadmissibleTerm => "inadmissible-term"
  | .nonNativeRelation => "non-native-relation"
  | .stratification => "stratification-violation"
  | .exFalsoDisallowed => "ex-falso-disallowed"
  | .modeOnlyRule => "mode-only-rule"
  | .openAssumptions => "open-assumptions"
  | .unrecordableTheorem => "unrecordable-theorem"

def readViolation (s : String) : Except String ND.Violation :=
  match allViolations.find? (violationName · = s) with
  | some v => pure v
  | none => throw s!"unknown violation {s}"

def readMode : String → Except String ND.Mode
  | "UL-Core" => pure .core
  | "UL-Minimal" => pure .min
  | "UL-Intuitionistic" => pure .int
  | m => throw s!"unknown mode {m}"

def readSide : String → Except String ND.Side
  | "left" => pure .left
  | "right" => pure .right
  | s => throw s!"unknown side {s}"

def readDir : String → Except String ND.Dir
  | "left-to-right" => pure .ltr
  | "right-to-left" => pure .rtl
  | d => throw s!"unknown direction {d}"

/-- A `ProofNode` of `src/deduction.ts`. A template and a domain constraint are read under their
quantifier's variable; every other item is closed, an eigenvariable or witness variable in it
being a handle, as the kernel reads it. A universal elimination or an existential introduction
with a constraint proof is the constructor that checks one (`allEC`, `exIC`). -/
partial def readProof (j : Json) : Except String (ND.Proof String) := do
  let str (k : String) : Except String String := j.getObjValAs? String k
  let optStr (k : String) : Except String (Option String) :=
    match optField j k with
    | some v => some <$> fromJson? v
    | none => pure none
  let item (k : String) : Except String (Item String) := do readItem [] (← j.getObjVal? k)
  let sub (k : String) : Except String (ND.Proof String) := do readProof (← j.getObjVal? k)
  let template : Except String (Item String × Option (Item String)) := do
    let v ← str "variable"
    let δ ← match optField j "domainConstraint" with
      | some c => some <$> readItem [v] c
      | none => pure none
    return (← readItem [v] (← j.getObjVal? "templateBody"), δ)
  let cells : Except String (ND.Proof String) := do
    (← j.getObjValAs? (Array Json) "cellProofs").toList.foldrM (init := .cnil) fun cp acc => do
      return .ccons (← cp.getObjValAs? String "cell") (← readProof (← cp.getObjVal? "proof")) acc
  match ← str "kind" with
  | "live-ground" =>
    return .liveGround (← str "boundary") (← readPol (← str "polarity")) (← item "item") (← optStr "baseId")
  | "assume" => return .assume (← str "assumptionId") (← str "boundary")
  | "weaken-boundary" => return .weaken (← sub "proof") (← str "toBoundary")
  | "implies-intro" =>
    return .impI (← str "boundary") (← str "assumptionId") (← item "antecedent") (← sub "body")
  | "implies-elim" => return .impE (← sub "premise") (← sub "conditional")
  | "and-intro" => return .andI (← sub "left") (← sub "right")
  | "and-elim" => return .andE (← sub "pair") (← readSide (← str "side"))
  | "or-intro" => return .orI (← sub "witness") (← readSide (← str "side")) (← item "other")
  | "or-cover-intro" => return .orCover (← str "boundary") (← item "left") (← item "right") (← cells)
  | "or-elim" =>
    return .orE (← sub "disjunction") (← str "leftAssumpId") (← sub "leftBranch")
      (← str "rightAssumpId") (← sub "rightBranch")
  | "cover-glue" => return .glue (← str "boundary") (← item "item") (← cells)
  | "forall-intro" =>
    let (body, δ) ← template
    return .allI (← str "boundary") (← str "domain") (← str "eigenvar") body δ
      (← optStr "constraintAssumpId") (← sub "body")
  | "forall-elim" =>
    match optField j "constraintProof" with
    | some c => return .allEC (← sub "universal") (← str "term") (← readProof c)
    | none => return .allE (← sub "universal") (← str "term")
  | "exists-intro" =>
    let (body, δ) ← template
    match optField j "constraintProof" with
    | some c => return .exIC (← str "witnessTerm") (← str "domain") body δ (← sub "witnessProof") (← readProof c)
    | none => return .exI (← str "witnessTerm") (← str "domain") body δ (← sub "witnessProof")
  | "exists-elim" =>
    return .exE (← sub "existential") (← str "witnessVar") (← str "assumptionId")
      (← optStr "constraintAssumpId") (← sub "body")
  | "flip-intro" => return .flipI (← sub "inner")
  | "flip-elim" => return .flipE (← sub "inner")
  | "equiv-refl" => return .eqRefl (← str "boundary") (← str "term")
  | "equiv-subst" =>
    let pos ← match optField j "position" with
      | some p => some <$> fromJson? p
      | none => pure none
    return .eqSubst (← sub "equivProof") (← sub "targetProof") (← readDir (← str "direction")) pos
  | "refl-intro" => return .reflI (← str "boundary") (← item "reflItem")
  | "ex-falso-bottom" => return .efq (← sub "bottomProof") (← item "target")
  | k => throw s!"unknown proof kind {k}"

/-- The `Env` of a derivation from the kernel's answers on the names it uses: the pairs and names
listed hold, every other fails, a meet not listed is unknown, a reflection not listed undetermined.
Live grounds and reflections are matched up to the order of an atom's roles (`Item.canon`). -/
def readEnv (j : Json) : Except String (ND.Env String) := do
  let declared ← j.getObjValAs? (List String) "declared"
  let refines ← j.getObjValAs? (List (String × String)) "refines"
  let meets ← (← j.getObjValAs? (Array Json) "meets").toList.mapM fun m => do
    let s ← match ← m.getObjValAs? String "kind" with
      | "overlap" => ND.MeetS.overlap <$> m.getObjValAs? String "meet"
      | "disjoint" => pure .disjoint
      | "unknown" => pure .unknown
      | k => throw s!"unknown meet kind {k}"
    return ((← m.getObjValAs? String "left"), (← m.getObjValAs? String "right"), s)
  let witnessed ← (← j.getObjValAs? (Array Json) "witnessed").toList.mapM fun w => do
    return ((← w.getObjValAs? String "boundary"), (← w.getObjValAs? (List String) "cells"))
  let admissible ← j.getObjValAs? (List (String × String)) "admissible"
  let native ← j.getObjValAs? (List (String × String)) "native"
  let handles ← j.getObjValAs? (List String) "handles"
  let stateHandles ← j.getObjValAs? (List String) "stateHandles"
  let live ← (← j.getObjValAs? (Array Json) "live").toList.mapM fun e => do
    return ((← e.getObjValAs? String "boundary"), (← readPol (← e.getObjValAs? String "polarity")),
      (← readItem [] (← e.getObjVal? "item")).canon, (← e.getObjValAs? (List String) "bases"))
  let refl ← (← j.getObjValAs? (Array Json) "reflections").toList.mapM fun e => do
    let v ← match ← e.getObjVal? "value" with
      | .str "+" => pure (ND.ReflVal.value true)
      | .str "-" => pure (ND.ReflVal.value false)
      | .str "undetermined" => pure ND.ReflVal.undetermined
      | v => ND.ReflVal.refused <$> readViolation (← v.getObjValAs? String "refused")
    return ((← readItem [] (← e.getObjVal? "item")).canon, v)
  let monotone ← j.getObjValAs? Bool "monotone"
  let collisionFree ← j.getObjValAs? Bool "collisionFree"
  return {
    declared := fun b => declared.contains b
    refines := fun a b => refines.contains (a, b)
    meet := fun a b =>
      match meets.find? fun (l, r, _) => l == a && r == b with
      | some (_, _, s) => s
      | none => .unknown
    witnessed := fun b cs => witnessed.contains (b, cs)
    admissible := fun d h => admissible.contains (d, h)
    native := fun b r => native.contains (b, r)
    handle := fun h => handles.contains h
    stateHandle := fun h => stateHandles.contains h
    live := fun b p a =>
      (live.find? fun (b', p', a', _) => b' == b && p' == p && a' == a.canon).map (·.2.2.2)
    refl := fun r =>
      match refl.find? (·.1 == r.canon) with
      | some (_, v) => v
      | none => .undetermined
    monotone, collisionFree }

def groundJson (g : ND.Ground String) : Json :=
  Json.mkObj [("boundary", g.b), ("polarity", writePol g.p), ("item", writeItem g.item)]

/-- A result of `verify` or `admitDerivation`; an accepted one with its covers (`Proof.covers`). -/
def derivationJson (n : ND.Proof String) : Except ND.Violation (ND.Concl String) → Json
  | .ok c => Json.mkObj [("ok", Json.mkObj [("boundary", c.b), ("polarity", writePol c.p),
      ("item", writeItem c.item), ("ids", toJson c.ids),
      ("grounds", Json.arr (c.grounds.toArray.map groundJson)),
      ("covers", Json.arr (n.covers.toArray.map fun (b, cs) =>
        Json.mkObj [("boundary", b), ("cells", toJson cs)]))])]
  | .error v => Json.mkObj [("error", violationName v)]

/-- `verify` and `admitDerivation` of each derivation in each of its modes. -/
def runDerivations (ds : Json) : Except String Json := do
  let out ← (← fromJson? (α := Array Json) ds).mapM fun d => do
    let env ← readEnv (← d.getObjVal? "env")
    let n ← readProof (← d.getObjVal? "proof")
    let modes ← (← d.getObjValAs? (List String) "modes").mapM readMode
    return Json.arr (modes.toArray.map fun m =>
      Json.mkObj [("verify", derivationJson n (ND.verify env m n)),
        ("admit", derivationJson n (ND.admitDerivation env m n))])
  return Json.mkObj [("derivations", Json.arr out)]

def run (j : Json) : Except String Json := do
  if let some ds := optField j "derivations" then
    return ← runDerivations ds
  if let some ds := optField j "definitions" then
    return ← runDefinitions ds
  let (σ, Q) ← readState j
  if let some mode := optField j "refine" then
    let request ← match optField mode "request" with
      | some req => (some ·) <$> readRequest req
      | none => pure none
    let recordLinks ← match optField mode "recordLinks" with
      | some v => (← fromJson? (α := Array Json) v).toList.mapM readLinks
      | none => pure []
    let requestLinks ← match optField mode "requestLinks" with
      | some v => readLinks v
      | none => pure []
    let σ ← withGates σ request mode
    let σs := recordStates σ recordLinks
    return Json.mkObj [("refine", Json.mkObj (obligationsJson σ ++
      [("standing", standingJson σs), ("provenance", provenanceJson σs)] ++
      (request.toList.map fun r =>
        ("request", requestJson { σ with reflectionLinks := requestLinks } r))))]
  let maxRules : Option Nat := (optField j "maxRules").bind fun v => (fromJson? v).toOption
  match evalPi σ Q with
  | .error e => return errorJson e
  | .ok P =>
    if let some m := maxRules then
      if P.length > m then
        return Json.mkObj [("skipped", Json.mkObj [("reason", "rules"), ("rules", P.length), ("limit", m)])]
    let U := univ σ Q
    let U₀ := univ σ []
    let m := model P
    return Json.mkObj [("ok", Json.mkObj [("boundaries", toJson σ.alg.bounds),
      ("universe", Json.arr (U.toArray.map writeItem)), ("rules", P.length),
      ("values", Json.arr (slotValues m σ.alg.bounds U)),
      ("laws", Json.mkObj (σ.alg.lawsB.map fun (name, ok) => (name, toJson ok))),
      ("theorems", Json.arr (σ.theorems.toArray.map fun t =>
        Json.mkObj [("inForce", toJson (t.inForce σ)), ("chained", toJson (t.chained σ.alg)),
          ("live", toJson (thmLive σ U U₀ m t))]))])]

partial def readAll (s : IO.FS.Stream) (acc : String) : IO String := do
  let line ← s.getLine
  if line.isEmpty then return acc else readAll s (acc ++ line)

def main : IO UInt32 := do
  let input ← readAll (← IO.getStdin) ""
  match Json.parse input >>= run with
  | .ok out =>
    IO.println out.compress
    return 0
  | .error e =>
    IO.eprintln s!"pieval: {e}"
    return 1
