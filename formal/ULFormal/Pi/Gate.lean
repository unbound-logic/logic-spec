import ULFormal.TwoReadings
import ULFormal.Pi.Shape

/-!
# The three programs of the gate of `RefineBoundary`

A request to refine a boundary is judged on `Π(Σ, Q)` read three times (`spec/core.md` §2 item 7,
CORE-23), each program within the next:

* `settlesOn`, the rules that only the evidence can make: observations, incompatibilities and
  collapses, the calculus over the items they name, and of the registry, the closures and the values
  of reflections what no refinement target had a part in;
* `speaksOn`, the rules that may speak for a request: those of `Π(Σ, Q)`, where a recorded theorem
  also requires the reflections and the identities that its proof introduces
  (`RecordedTheorem.withOwn`);
* `contestsOn`, the rules that may contest it: every rule of either, and those of the covers that only
  a refinement target, or nothing, refutes.

`ULFormal.TwoReadings` takes the fixpoint over them: `settled` is what the first derives while every
`not` is read against all that the third may derive, `possible` what the third derives when `not`
fails on what is settled alone, and `certain` what the second derives when `not` fails on all that is
possible. This file holds the definitions, which are executable; `ULFormal.Pi.GateMono` proves the
inclusions. `Π(Σ)` itself (`pi`) is as it was and reads nothing of this.

The items of the evidence, and those of the query, are closed under parts by the registry of `Σ`
itself. The registry without the targets, the covers that stand, and the values of reflections are data
(`Gate`); each program takes of them only what `Σ` has as well, or adds them to it, so that the
inclusions hold for every state.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N]

/-! ## What a check leaves out -/

/-- The refinement targets of a check: every marked one, and that of the request. -/
def State.marks (σ : State N) (r : Refinement N) : List N := σ.targets ++ [r.dst]

/-- The targets that the evidence is read without: all but those that the refined boundary lies
below. -/
def State.leftOut (σ : State N) (r : Refinement N) (t : N) : Bool :=
  memB t (σ.marks r) && !σ.alg.refines r.src t

/-- Whether an item names a target that is left out, at any depth. -/
def State.namesLeftOut (σ : State N) (r : Refinement N) (a : Item N) : Bool :=
  a.boundaries.any (σ.leftOut r)

/-! ## A theorem with what its proof introduces -/

/-- Which of the grounds that a proof introduces count for what speaks for a request: a reflection, or
an identity `t ≈_B t`. -/
def Item.countsAsOwn : Item N → Bool
  | .refl _ _ _ _ _ => true
  | .equiv _ l r => decide (l = r)
  | _ => false

/-- The grounds that an entry of `RecordedTheorem.own` stands for, with the handles of `A`. -/
def Introduced.grounds (A : BoundaryAlgebra N) : Introduced N → List (Ground N)
  | .ground g => [g]
  | .over b d => (A.handles d).map fun h => ⟨b, .pos, .equiv b (.fvar h) (.fvar h)⟩

/-- The reflections and the identities that the proof of `t` introduces, read with the registry `A`. -/
def RecordedTheorem.introduced (A : BoundaryAlgebra N) (t : RecordedTheorem N) : List (Ground N) :=
  (t.own.flatMap (Introduced.grounds A)).filter fun g => g.item.countsAsOwn

/-- The theorem that also requires what its proof introduces. -/
def RecordedTheorem.withOwn (A : BoundaryAlgebra N) (t : RecordedTheorem N) : RecordedTheorem N :=
  { t with grounds := t.grounds ++ t.introduced A }

/-- `Σ` with every recorded theorem read so. It tracks those items too. -/
def State.withOwn (σ : State N) : State N :=
  { σ with theorems := σ.theorems.map (RecordedTheorem.withOwn σ.alg) }

/-! ## The items of the evidence -/

/-- Each item that an observation, an incompatibility or a collapse names, past ones included, with the
boundary it was named on. -/
def State.namedOn (σ : State N) : List (N × Item N) :=
  σ.observations.map (fun o => (o.b, o.item)) ++
    σ.incompatibilities.flatMap (fun c => [(c.b, c.left), (c.b, c.right)]) ++
    σ.collapses.flatMap (fun c => [(c.b, c.item), (c.b, .imp c.item .bot)]) ++
    σ.historyOn

/-- The roots of the evidence: the items named on a boundary that is not left out, when they name no
such boundary themselves. -/
def State.evidenceRoots (σ : State N) (r : Refinement N) : List (Item N) :=
  (σ.namedOn.filter fun p => !σ.leftOut r p.1 && !σ.namesLeftOut r p.2).map Prod.snd

/-- `Σ` as it tracks the roots of the evidence, `⊥` and nothing else. -/
def State.evidenceOnly (σ : State N) (r : Refinement N) : State N :=
  { σ with
    observations := []
    incompatibilities := []
    collapses := []
    theorems := []
    history := σ.evidenceRoots r }

/-- The items of a check. -/
structure GateItems (N : Type) where
  /-- The items of the evidence and their parts. -/
  evidence : List (Item N)
  /-- The items that `settlesOn` may read: those, and what the query asks unless an act tracks it that
  gives no evidence. -/
  readable : List (Item N)
  /-- The items that `Σ` tracks, those of `RecordedTheorem.withOwn` included, and their parts. -/
  tracked : List (Item N)
  /-- All of them, with those of the query. -/
  all : List (Item N)

/-! ## The registry and the state of the evidence -/

/-- The registry as both readings of it agree, `Σ`'s own and the one without the targets. A cover
counts when it is one of the minimal covers of `Σ` and the other reading has it too; the empty cover of
a boundary counts always. -/
def State.evidenceAlg (σ : State N) (r : Refinement N) : BoundaryAlgebra N :=
  let A := σ.alg
  let W := (σ.gate r).without
  let Bs := A.bounds.filter fun b => !σ.leftOut r b && memB b W.bounds
  { A with
    bounds := Bs
    refines := fun b' b => memB b' Bs && memB b Bs && A.refines b' b && W.refines b' b
    meet := fun b c =>
      match A.meet b c with
      | .overlap m => bif decide (W.meet b c = .overlap m) then .overlap m else .unknown
      | _ => .unknown
    handles := fun d =>
      bif σ.leftOut r d then [] else (A.handles d).filter fun h => memB h (W.handles d)
    native := fun d rel => A.native d rel && W.native d rel
    covers := fun b => (A.minimalCovers b).filter fun cells =>
      decide (cells = []) || memB cells (W.covers b) || W.witnessed b cells }

/-- `Σ` as the evidence alone makes it: no theorem, no closed slot, only the closed domains that are no
target and have the same handles without the targets, and only the values that may settle. -/
def State.evidencePart (σ : State N) (r : Refinement N) : State N :=
  let AE := σ.evidenceAlg r
  { σ with
    alg := AE
    incompatibilities := σ.incompatibilities.filter fun c => memB c.b AE.bounds
    collapses := σ.collapses.filter fun c => memB c.b AE.bounds
    closed := σ.closed.filter fun d =>
      !memB d (σ.marks r) && subB (σ.alg.handles d) ((σ.gate r).without.handles d)
    slotClosed := []
    theorems := []
    reflections := σ.reflections.filter fun v =>
      memB v (σ.gate r).speaking && memB v (σ.gate r).settling }

/-- `Σ` as it may speak for a request. -/
def State.speaks (σ : State N) (r : Refinement N) : State N :=
  { σ.withOwn with reflections := σ.reflections.filter fun v => memB v (σ.gate r).speaking }

/-- `Σ` where a cover that only a target refutes is witnessed, by which a theorem that names it may
contest a request. -/
def State.loosened (σ : State N) (r : Refinement N) : State N :=
  { σ with alg := { σ.alg with
      witnessed := fun b cells => σ.alg.witnessed b cells || (σ.gate r).loose.witnessed b cells } }

/-! ## The instances and rules of each program -/

/-- Whether an instance rests on the evidence: its conclusion and every premise of every alternative lie
on `Bs` over the readable items, and over the items of the evidence when its conclusion does. -/
def Inst.strict (Bs : List N) (E₀ UE : List (Item N)) (i : Inst N) : Bool :=
  memB i.b Bs && memB i.a UE && i.reqs.all fun alts => alts.all fun alt => alt.all fun pr =>
    pr.inRange Bs UE && (memB pr.a E₀ || !memB i.a E₀)

/-- Cover-Gluing and `∨` by cover for the covers of `W` that are none of `A`. -/
def looseInsts (A W : BoundaryAlgebra N) (U : List (Item N)) : List (Inst N) :=
  A.bounds.flatMap fun b => (W.minimalCovers b).flatMap fun cells =>
    bif memB cells (A.minimalCovers b) then []
    else U.flatMap fun a =>
      pols.map (fun p => ⟨b, p, a, cells.map fun c => [[L c p a]]⟩) ++
        match a with
        | .or x y => [⟨b, .pos, a, cells.map fun c => [[L c .pos x], [L c .pos y]]⟩]
        | _ => []

/-- The rules of an instance that may contest: a conclusion over the items of the evidence takes its
premises from the tracked items only, any other from all of them. -/
def instRulesContesting (Bs : List N) (E₀ U₀ U : List (Item N)) (i : Inst N) :
    Program (PiAtom N) :=
  bif memB i.a E₀ then instRules Bs (U.filter fun a => memB a U₀) i else instRules Bs U i

variable [Ord N]

/-- The items of the check of `r` with the query `Q`. -/
def gateItems (σ : State N) (r : Refinement N) (Q : List (Item N)) : GateItems N :=
  let σE := σ.evidenceOnly r
  let evidence := univ σE []
  let asked := univ σE (Q.filter fun a => !σ.namesLeftOut r a)
  let acts := univ { σ with theorems := [] } []
  let own := σ.withOwn
  let all := univ own Q
  let ground := (univ σ []).filter fun a => memB a evidence
  { evidence := ground
    readable := all.filter fun a => memB a ground || (memB a asked && !memB a acts)
    tracked := univ own []
    all := all }

/-- The instances that settle: those of the state of the evidence that rest on the evidence. -/
def settlingInsts (σ : State N) (r : Refinement N) (G : GateItems N) : List (Inst N) :=
  let σE := σ.evidencePart r
  (instances σE G.readable).filter (Inst.strict σE.alg.bounds G.evidence G.readable)

/-- The program of what may settle a conflict. -/
def settlesOn (σ : State N) (r : Refinement N) (G : GateItems N) : Program (PiAtom N) :=
  let AE := σ.evidenceAlg r
  (settlingInsts σ r G).flatMap (instRules₂ σ.alg.bounds G.tracked G.all) ++
    collRules AE.bounds G.readable ++ obsRules AE G.readable

/-- The program of what may speak for the request. -/
def speaksOn (σ : State N) (r : Refinement N) (G : GateItems N) : Program (PiAtom N) :=
  piOn₂ (σ.speaks r) G.tracked G.all

/-- The instances that contest: those of `Σ`, a theorem's with and without what its proof introduces
and with a cover that stands, those of such covers, and every value that may contest. -/
def contestingInsts (σ : State N) (r : Refinement N) (U : List (Item N)) : List (Inst N) :=
  instances σ U ++ thmInsts σ.withOwn ++ thmInsts (σ.loosened r) ++
    looseInsts σ.alg (σ.gate r).loose U ++
    reflInsts { σ with reflections := (σ.gate r).contesting }

/-- The program of what may contest the request. -/
def contestsOn (σ : State N) (r : Refinement N) (G : GateItems N) : Program (PiAtom N) :=
  (contestingInsts σ r G.all).flatMap
      (instRulesContesting σ.alg.bounds G.evidence G.tracked G.all) ++
    collRules σ.alg.bounds G.all ++ obsRules σ.alg G.all

/-! ## The programs without the claim of the request -/

/-- Whether an atom says `+u`, as a record or as `Live`. -/
def PiAtom.claims (u : Item N) : PiAtom N → Bool
  | .record _ .pos a => decide (a = u)
  | .live _ .pos a => decide (a = u)
  | _ => false

/-- A program without the rules that conclude `+u`, by which M2 is read. -/
def silenced (u : Item N) (P : Program (PiAtom N)) : Program (PiAtom N) :=
  P.filter fun rl => !rl.head.claims u

/-! ## No loosening -/

/-- No loosening, for the check of `r` with the query `Q`: over the items of `pi σ Q`, what is certain
in the three programs of the gate is true in the well-founded model of `pi σ Q`, and what is not false
in that model is possible. The programs are read with none of their rules left out, so this is not the
reading of M2 (`silenced`). -/
structure NoLoosening (σ : State N) (r : Refinement N) (Q : List (Item N)) : Prop where
  certain_true : ∀ x ∈ certain (settlesOn σ r (gateItems σ r Q)) (contestsOn σ r (gateItems σ r Q))
      (speaksOn σ r (gateItems σ r Q)), x.item ∈ univ σ Q → x ∈ (wfs (pi σ Q)).1
  notFalse_possible : (wfs (pi σ Q)).2 ⊆
      possible (settlesOn σ r (gateItems σ r Q)) (contestsOn σ r (gateItems σ r Q))

end ULFormal.Pi
