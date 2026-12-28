import ULFormal.Pi.MT6
import ULFormal.Pi.Gate

/-!
# `RefineBoundary` and its admission check

The transition `RefineBoundary(B → B' = B ⊓ [δ])` of `spec/core.md` §2 item 7, its record in `Σ`,
the `M1 + M2` check that admits or refuses it, the revision obligations against an admitted
refinement, and the transitions that reach a downstream state.

* **The transition.** As in the kernel (`refineBoundary` in `src/engine.ts`), `B'` is a boundary
  that a `Declare` has declared before; `RefineBoundary` does not change the boundary algebra.
  `State.refine` keeps the request (`State.refinements`) and tracks nothing (CORE-18); it adds no
  observation and no constraint. That `B'` is `B ⊓ [δ]` is what the check verifies: `B' ⊑ B` and
  `B' ≠ ⊥_B`, a strict excision, and M1(iv), which gives `Dom(B') = {h ∈ Dom(B) : ¬Live -δ(h)}` where
  the check loosens nothing (`m1m2_sound` of `ULFormal.Pi.MT7`), under the domain monotonicity of
  item 6.
* **The check.** `m1m2Refusal σ r` gives the first reason, in the kernel's order, why the request
  `r` is refused, and `none` only after its last condition (default-deny); `m1m2 σ r` admits when it
  gives none. What speaks against the request is read in what is possible and what speaks for it in what is
  certain (CORE-23, `readFor`), over the three programs of `ULFormal.Pi.Gate`, with the kernel's query
  sets: `[u]` for M2, `u` with `δ(h)` of every `h ∈ Dom(B)` for M1(i) and M1(iv), and `u` with `δ(s)` of
  every surviving handle `s` for M1(iii). M2 asks for a certain `-` record of `u` on `B` in the programs
  without the rules that conclude `+u` (`GateRead.silence`). An error of a reading refuses (`readError`),
  and so does one of `evalPi` for `[u]`, whose status a refusal of M2 reports. M1(i) follows the links of
  CORE-22 between pairs of a boundary and a signed literal (`linkEdges`), those of the laws that are
  possibly `Live` and of the theorems that may contest: from each literal of `+δ`, on
  every boundary, it grows the set of the pairs that a path reaches, and refuses when that set holds a
  literal of `+u` on `B'`. A reflection whose stage lies ahead, or was closed by no act of the evidence, is
  a link when `δ` touches what it
  judges, by a set of literals without signs and boundaries (`touchStep`); for one of a stage that has
  closed, that is data of `Σ` (`State.reflectionLinks`). Both sets are grown by rounds and the check
  refuses unless they have closed (`linkNotClosed`), so that no fuel can cut a path short. M1(ii) reads the free handles of
  `δ` (`Item.handles`) against `Dom(B)` and the algebra's judgment `contingent B`.
* **Obligations.** `refinementObligations σ` lists `(r, v)` for every admitted refinement `r` whose
  obligations can be read and every `v ∈ Dom(B')` for which `Live -δ(v)` is possible on `B`, each `r`
  read with the query set of M1(iv) (`State.keptOf`).
* **Downstream.** `Step` has one constructor per transition of item 7 (`Observe±`, `Retract`,
  `Withdraw`, an admitted `RefineBoundary`, `Constrain` of an incompatibility or a collapse,
  `CloseDomain`, and `Declare` with `WitnessCover`, which change the algebra behind its interface
  and may mark refinement targets), one for recording a theorem (item 12), and one for the reflection
  values, the reflection links and the data of the gate (`Gate`) that a new stage gives.
  `Reach` is its reflexive-transitive closure.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-! ## Handles, relations and literals of an item -/

/-- The handle a position holds, if it holds one. -/
def Term.handles : Term N → List N
  | .fvar h => [h]
  | .bvar _ => []

/-- The handles an item names outside the quantifiers binding them, the target of a reflection
included, as the kernel's `collectHandles` collects them. A locally nameless item writes a bound
variable as `bvar`, so no bound variable is a handle. -/
def Item.handles : Item N → List N
  | .atom _ roles => roles.flatMap fun x => x.2.handles
  | .bot => []
  | .equiv _ l r => l.handles ++ r.handles
  | .flip a => a.handles
  | .and a c => a.handles ++ c.handles
  | .or a c => a.handles ++ c.handles
  | .imp a c => a.handles ++ c.handles
  | .quant _ _ body => body.handles
  | .quantC _ _ body δ => body.handles ++ δ.handles
  | .refl _ _ _ _ t => t.handles
  | .ref _ => []

/-- The relations of the atoms of an item at any depth, the target of a reflection included, as
the kernel's `collectRelations` collects the relations a target relation can be (a relation name
holding `≈` is quoted there, so no congruence is one). -/
def Item.relations : Item N → List N
  | .atom rel _ => [rel]
  | .bot => []
  | .equiv _ _ _ => []
  | .flip a => a.relations
  | .and a c => a.relations ++ c.relations
  | .or a c => a.relations ++ c.relations
  | .imp a c => a.relations ++ c.relations
  | .quant _ _ body => body.relations
  | .quantC _ _ body δ => δ.relations ++ body.relations
  | .refl _ _ _ _ t => t.relations
  | .ref _ => []

/-- The signed literals of an item under classical polarity, as M1(i) collects them (CORE-22): each
relation, each congruence `≈_D`, `⊥` and each named reference, with a polarity that a flip and the
antecedent of a conditional reverse. The domain constraint of a `∀` gives its literals with both
signs, since the `-` record of such a `∀` rests on `+` of its constraint, and the domain constraint
of an `∃` keeps the polarity. The literals of a reflection item are the relations of the item it
judges, quoted, or `⊥` quoted when it has none. -/
def Item.lits : Pol → Item N → List (Lit N)
  | p, .atom rel _ => [(p, .rel rel)]
  | p, .equiv d _ _ => [(p, .eqv d)]
  | p, .flip a => a.lits p.opp
  | p, .and a c => a.lits p ++ c.lits p
  | p, .or a c => a.lits p ++ c.lits p
  | p, .imp a c => a.lits p.opp ++ c.lits p
  | p, .quant _ _ body => body.lits p
  | p, .quantC .all _ body δ => δ.lits p ++ δ.lits p.opp ++ body.lits p
  | p, .quantC .ex _ body δ => δ.lits p ++ body.lits p
  | p, .bot => [(p, .bot)]
  | p, .refl _ _ _ _ t =>
    match t.relations with
    | [] => [(p, .qbot)]
    | rs => rs.map fun rel => (p, .qrel rel)
  | p, .ref n => [(p, .ref n)]

/-- What the literals of an item are about, without their signs. -/
def Item.litAtoms (a : Item N) : List (LitAtom N) := (a.lits .pos).map (·.2)

/-- The item is a reflection at a stage, `Refl_k@Σ_t(J)`. One without a stage takes no value
(item 14, Structural) and gives no link. -/
def Item.staged : Item N → Bool
  | .refl _ (some _) _ _ _ => true
  | _ => false

/-- What a reflection item judges: the item of its judgment. -/
def Item.judged : Item N → List (Item N)
  | .refl _ _ _ _ t => [t]
  | _ => []

/-! ## Statuses -/

/-- The local status of a slot (item 14, Reporting), as the kernel reads it. -/
inductive LocalStatus where
  | grounded
  | excluded
  | collision
  | open_
  deriving DecidableEq, Repr

/-- `Excluded` or `Collision`: the slot is refuted (M2). -/
def LocalStatus.refuted : LocalStatus → Bool
  | .excluded => true
  | .collision => true
  | _ => false

/-- The values `wfs` computes: the true atoms and the atoms that are not false. -/
abbrev PiValues (N : Type) := List (PiAtom N) × List (PiAtom N)

section Status

variable [DecidableEq N]

/-- The local status of `(b, a)` in the values `w`, in the kernel's order (`localStatus`):
`Collision` when `coll(b, a)` is not false, else `Grounded` when `rec(b, +, a)` is true, else
`Excluded` when `rec(b, -, a)` is true, else `Open`. -/
def statusOf (w : PiValues N) (b : N) (a : Item N) : LocalStatus :=
  bif memB (.coll b a) w.2 then .collision
  else bif memB (.record b .pos a) w.1 then .grounded
  else bif memB (.record b .neg a) w.1 then .excluded
  else .open_

/-- `live(b, p, a)` is true in the values `w`: the record is `Live`. -/
def liveIn (w : PiValues N) (b : N) (p : Pol) (a : Item N) : Bool := memB (.live b p a) w.1

/-- `live(b, p, a)` is in the set of atoms `X`. -/
def hasLive (X : List (PiAtom N)) (b : N) (p : Pol) (a : Item N) : Bool := memB (.live b p a) X

/-- `rec(b, p, a)` is in the set of atoms `X`. -/
def hasRecord (X : List (PiAtom N)) (b : N) (p : Pol) (a : Item N) : Bool := memB (.record b p a) X

/-- `obs(b, a)` is in the set of atoms `X`: a conflict on `b` or on a boundary below it. -/
def obstructed (X : List (PiAtom N)) (b : N) (a : Item N) : Bool := memB (.obs b a) X

end Status

/-! ## The check -/

/-- Why `RefineBoundary` refuses a request. The first three are the kernel's throws, before it
evaluates anything; `linkNotClosed` is the check's own default-deny, which no kernel decision has. -/
inductive Refusal (N : Type) where
  /-- `B'` is not a declared boundary other than `⊥_B` that refines `B`. -/
  | notSubBoundary
  /-- The universal or the criterion names a handle outside `Dom(⊤_B)`. -/
  | outsideDomains
  /-- The universal or the criterion names a boundary outside `𝔅(Σ)`. -/
  | undeclaredBoundary
  /-- `M1-target-absent`. -/
  | targetAbsent
  /-- `M1-empty-excision`. -/
  | emptyExcision
  /-- `M2-out-of-sort`: the universal is no `∀` over `B`. -/
  | outOfSort
  /-- `pre-target-parents`: the refinement target has more than one parent. -/
  | targetParents (t : N)
  /-- `M2-not-refuted`, with the status the universal has on `B`. -/
  | notRefuted (s : LocalStatus)
  /-- `M1-circular`: `δ` names the target relation. -/
  | circularDirect
  /-- `M1-circular`: a literal of `δ`, on some boundary, reaches a literal of the universal on `B'`
  along the links of CORE-22. -/
  | circularLink
  /-- The set of what `δ` reaches, or of what it touches, did not close within its fuel. -/
  | linkNotClosed
  /-- `M1-foreign-handle` or `M1-contingent-excision`: whether `δ` names a handle outside `Dom(B)`
  and whether it names a handle contingent in `B`. -/
  | namesHandle (foreign contingent : Bool)
  /-- `M1-unwitnessed-proxy`: a contingent handle is excised into an empty `B'`. -/
  | vacuousExcision
  /-- `M1-unwitnessed-proxy`: a surviving handle carries `Live -δ`. -/
  | survivorExcluded
  /-- `M1-unwitnessed-proxy`: no non-refuted surviving handle carries `Live +δ`. -/
  | noWitness
  /-- `M1-unbound-criterion`: the handle is excised without `Live -δ`, or kept with it. -/
  | unbound (h : N)
  /-- An evaluation the check needs is an error of `evalPi`, or one of the same kind over the programs of
  the gate. -/
  | evalError (e : PiError N)
  /-- The check reads a reflection on a stage that has no evaluation. -/
  | failedStage (a : Item N)
  /-- Two boundaries whose meet is ambiguous possibly hold opposite records of one item. -/
  | crossedMeet (b c : N)
  deriving Repr

/-- The kernel's verdict for a refusal: its violation code, or the class of its throw. -/
inductive Verdict where
  | admitted
  | notSubBoundary
  | outsideDomains
  | undeclaredBoundary
  | targetAbsent
  | emptyExcision
  | outOfSort
  | targetParents
  | notRefuted
  | circular
  | foreignHandle
  | contingentExcision
  | unwitnessedProxy
  | unboundCriterion
  | linkNotClosed
  | evalError
  deriving DecidableEq, Repr

/-- The verdict of a refusal. `namesHandle` reads `M1-foreign-handle` when `δ` names a handle
outside `Dom(B)`; the kernel reports the first offending handle, so a criterion with both kinds
may read either (`test/formal/lean-pi.ts` compares the flags). -/
def Refusal.verdict : Refusal N → Verdict
  | .notSubBoundary => .notSubBoundary
  | .outsideDomains => .outsideDomains
  | .undeclaredBoundary => .undeclaredBoundary
  | .targetAbsent => .targetAbsent
  | .emptyExcision => .emptyExcision
  | .outOfSort => .outOfSort
  | .targetParents _ => .targetParents
  | .notRefuted _ => .notRefuted
  | .circularDirect => .circular
  | .circularLink => .circular
  | .linkNotClosed => .linkNotClosed
  | .namesHandle foreign _ => bif foreign then .foreignHandle else .contingentExcision
  | .vacuousExcision => .unwitnessedProxy
  | .survivorExcluded => .unwitnessedProxy
  | .noWitness => .unwitnessedProxy
  | .unbound _ => .unboundCriterion
  | .evalError _ => .evalError
  | .failedStage _ => .evalError
  | .crossedMeet _ _ => .evalError

section Check

variable [DecidableEq N] [Ord N]

/-- The instance `A(h)` of the universal's body when the universal is a `∀`, as M1(iii) reads it;
none otherwise. -/
def Refinement.targetInst (r : Refinement N) (h : N) : List (Item N) :=
  match r.universal with
  | .quant .all _ body => [(body.open h).canon]
  | .quantC .all _ body _ => [(body.open h).canon]
  | _ => []

/-- The handles of `Dom(B)` that `B'` keeps. -/
def Refinement.survivors (A : BoundaryAlgebra N) (r : Refinement N) : List N :=
  (A.handles r.src).filter fun h => memB h (A.handles r.dst)

/-- The query set of M1(iii): the universal, which brings `A(s)` of every handle of `Dom(B)` with it, and
`δ(s)` of every surviving one. -/
def Refinement.probes (A : BoundaryAlgebra N) (r : Refinement N) : List (Item N) :=
  r.universal :: (r.survivors A).map fun h => r.criterion.open h

/-- The query set of M1(i) and M1(iv), and of the revision obligations of an admitted refinement: the
universal and `δ(h)` of every `h ∈ Dom(B)`, for the algebra `A` read. The refinement tracks none of
them. -/
def Refinement.bindQuery (A : BoundaryAlgebra N) (r : Refinement N) : List (Item N) :=
  r.universal :: (A.handles r.src).map fun h => r.criterion.open h

/-- The universal is a `∀` over `B`, a constrained `∀(x : B ⊓ [γ])` included: the sort check
that the kernel makes before evaluating (`M2-out-of-sort`). -/
def Refinement.inSort (r : Refinement N) : Bool :=
  match r.universal with
  | .quant .all d _ => decide (d = r.src)
  | .quantC .all d _ _ => decide (d = r.src)
  | _ => false

/-- The values of `Π(Σ)` for `Q`, passed on to `k`; an error of `evalPi` refuses. -/
def withValues (σ : State N) (Q : List (Item N)) (k : PiValues N → Option (Refusal N)) :
    Option (Refusal N) :=
  match evalPi σ Q with
  | .error e => some (.evalError e)
  | .ok P => k (wfs P)

/-- The checks before any evaluation, in the kernel's order: `B'` a declared sub-boundary of `B`
other than `⊥_B`, handles of `Dom(⊤_B)` only, boundaries of `𝔅(Σ)` only, the target relation in
the universal, a handle excised, and the universal a `∀` over `B`. -/
def preRefusal (A : BoundaryAlgebra N) (r : Refinement N) : Option (Refusal N) :=
  bif !A.declared r.src || !A.declared r.dst || decide (r.dst = A.bot) || !A.refines r.dst r.src then
    some .notSubBoundary
  else bif !(r.universal.handles ++ r.criterion.handles).all (memB · A.allHandles) then
    some .outsideDomains
  else bif !(r.universal.boundaries ++ r.criterion.boundaries).all (memB · A.bounds) then
    some .undeclaredBoundary
  else bif !memB r.target r.universal.relations then some .targetAbsent
  else bif (A.handles r.src).all (memB · (A.handles r.dst)) then some .emptyExcision
  else bif !r.inSort then some .outOfSort
  else none

/-- A refinement target of the check has one parent, a parent named twice counting once. -/
def parentsRefusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  ((σ.marks r).find? fun t =>
    match σ.alg.parents t with
    | [] => false
    | p :: ps => ps.any fun q => !decide (q = p)).map .targetParents

/-! ### What the check reads (CORE-23) -/

/-- One reading of `Σ` by a check: its items, the three programs over them, and what is certain and what
is possible. -/
structure GateRead (N : Type) where
  items : GateItems N
  settles : Program (PiAtom N)
  contests : Program (PiAtom N)
  speaks : Program (PiAtom N)
  certain : List (PiAtom N)
  possible : List (PiAtom N)

/-- The reading of three programs: `certain` and `possible` of `ULFormal.TwoReadings`, what is possible
worked out once. -/
def GateRead.of (G : GateItems N) (E A P : Program (PiAtom N)) : GateRead N :=
  let U := ULFormal.possible E A
  ⟨G, E, A, P, gamma P U, U⟩

/-- The reading with the rules left out that conclude `+u` (M2). -/
def GateRead.silence (u : Item N) (w : GateRead N) : GateRead N :=
  .of w.items (silenced u w.settles) (silenced u w.contests) (silenced u w.speaks)

/-- The reading of `σ` for the check of `r` with the query `Q`. -/
def gateRead (σ : State N) (r : Refinement N) (Q : List (Item N)) : GateRead N :=
  let G := gateItems σ r Q
  .of G (settlesOn σ r G) (contestsOn σ r G) (speaksOn σ r G)

/-- The Scoped Cut instances over an ambiguous pair that may contest, by the items that
`instRulesContesting` lets them read, and whose `Live` premises are both in `X`. -/
def contestingCuts (A : BoundaryAlgebra N) (G : GateItems N) (X : List (PiAtom N)) :
    List (AmbiguousCut N) :=
  (ambiguousCuts A [] G.all).filter fun cut =>
    (match cut.imp with
      | .imp _ c => !memB c G.evidence || (memB cut.ant G.tracked && memB cut.imp G.tracked)
      | _ => true) &&
    hasLive X cut.b1 .pos cut.ant && hasLive X cut.b2 .pos cut.imp

/-- Two boundaries whose meet is ambiguous and that hold opposite records of an item of `U` in `X`:
whether they overlap is needed then (item 14). -/
def crossedPair (A : BoundaryAlgebra N) (U : List (Item N)) (X : List (PiAtom N)) : Option (N × N) :=
  (A.bounds.flatMap fun b => A.bounds.map (b, ·)).find? fun p =>
    (match A.meet p.1 p.2 with
      | .ambiguous => true
      | _ => false) &&
    U.any fun a => hasRecord X p.1 .pos a && hasRecord X p.2 .neg a

/-- Why a reading refuses: an invalid state or query, those of `evalPi` over the items of the gate, those
that a proof introduces included (`checkPi`, whose own cuts are read of no program here); a reflection on
a stage without an evaluation; an ambiguous meet that a Scoped Cut needs with every rule of `contestsOn`
while nothing obstructs, or that opposite possible records need. -/
def readError (σ : State N) (r : Refinement N) (Q : List (Item N)) (w : GateRead N) :
    Option (Refusal N) :=
  let G := w.items
  let own := (σ.theorems.flatMap (RecordedTheorem.introduced σ.alg)).map (·.item)
  match checkPi σ (own ++ Q) G.tracked G.all [] with
  | .error e => some (.evalError e)
  | .ok _ =>
    match G.all.find? (memB · (σ.gate r).failed) with
    | some a => some (.failedStage a)
    | none =>
      let cuts := contestingCuts σ.alg G (gamma w.contests [])
      bif !cuts.isEmpty then some (.evalError (.ambiguousMeet cuts))
      else (crossedPair σ.alg G.all w.possible).map fun p => .crossedMeet p.1 p.2

/-- What the check of `r` reads of `σ` with the query `Q`, or why it refuses. -/
def readFor (σ : State N) (r : Refinement N) (Q : List (Item N)) : Except (Refusal N) (GateRead N) :=
  let w := gateRead σ r Q
  match readError σ r Q w with
  | some e => .error e
  | none => .ok w

/-- The reading for `Q`, passed on to `k`; an error of it refuses. -/
def withRead (σ : State N) (r : Refinement N) (Q : List (Item N))
    (k : GateRead N → Option (Refusal N)) : Option (Refusal N) :=
  match readFor σ r Q with
  | .error e => some e
  | .ok w => k w

/-- M2: with the claim's own word left out, the universal has a certain `-` record on `B`. A refusal
reports the status `s`, which counts that word. -/
def m2Refusal (r : Refinement N) (s : LocalStatus) (w : GateRead N) : Option (Refusal N) :=
  let u := r.universal.canon
  bif hasRecord (w.silence u).certain r.src .neg u then none else some (.notRefuted s)

/-! ### The links of M1(i) (CORE-22) -/

/-- A node of the links of `Σ`: a boundary of `𝔅(Σ)` and a signed literal. -/
abbrev LinkNode (N : Type) := N × Lit N

/-- The links that one law or one theorem gives: from each literal of `prem` on `src` to each literal
of `concl` on `dst`. -/
structure LinkBlock (N : Type) where
  src : N
  prem : List (Lit N)
  dst : N
  concl : List (Lit N)

/-- The nodes that one move takes `(D, l)` to: `(D', l)` for every `D' ⊑ D` (downward heredity), and
for every `D'` with a cover that `D` is a cell of (Cover-Gluing, `∨` by cover), one that is witnessed or
one that still stands (CORE-23). -/
def linkMoves (σ : State N) (r : Refinement N) (n : LinkNode N) : List (LinkNode N) :=
  (σ.alg.bounds.filter fun d => σ.alg.refines d n.1 ||
    (σ.alg.covers d ++ (σ.gate r).loose.covers d).any (memB n.1 ·)).map (·, n.2)

/-- The links on a boundary `D` (CORE-22, item 2), in the set `X`, with the items of `U`: from `+A`
to `+C` for a conditional `A → C` that is `Live +` on `D`; from `+S` to `+A` for a universal with the
constraint `S` and the body `A` that is `Live +` on `D`; from `+A` to `-C` and from `+C` to `-A` for an
incompatibility `A ⊥ C` registered on `D` or above; and from `+≈_E`, with `D ⊑ E`, to the literal of
each relational atom native to `E` that is `Live` on `D`, with the sign it is `Live` with. -/
def linksOn (σ : State N) (U : List (Item N)) (X : List (PiAtom N)) (d : N) : List (LinkBlock N) :=
  (U.flatMap fun a =>
      match a with
      | .imp x c => bif hasLive X d .pos (.imp x c) then [⟨d, x.lits .pos, d, c.lits .pos⟩] else []
      | .quantC .all e body δ =>
        bif hasLive X d .pos (.quantC .all e body δ) then [⟨d, δ.lits .pos, d, body.lits .pos⟩] else []
      | _ => []) ++
    (σ.incompatibilities.filter fun c => σ.alg.refines d c.b).flatMap (fun c =>
      [⟨d, c.left.lits .pos, d, c.right.lits .neg⟩, ⟨d, c.right.lits .pos, d, c.left.lits .neg⟩]) ++
    (σ.alg.bounds.filter fun e => σ.alg.refines d e).map fun e =>
      ⟨d, [(.pos, .eqv e)], d, U.flatMap fun a =>
        match a with
        | .atom rel roles =>
          bif σ.alg.native e rel then
            (pols.filter fun p => hasLive X d p (.atom rel roles)).map fun p => (p, .rel rel)
          else []
        | _ => []⟩

/-- Whether `g` is an identity `t ≈_B t`, with the same term on both sides. -/
def Ground.isIdentity (g : Ground N) : Bool :=
  match g.item with
  | .equiv _ l r => decide (l = r)
  | _ => false

/-- The grounds of `t` that link to its item (CORE-22, item 3; CORE-23): each that it requires, an
identity too, and each that its proof introduces, except an identity, which every state grounds without
a record. -/
def RecordedTheorem.linking (A : BoundaryAlgebra N) (t : RecordedTheorem N) : List (Ground N) :=
  t.grounds ++ (t.introduced A).filter (!·.isIdentity)

/-- The links of a recorded theorem that may contest (CORE-22, item 3; CORE-23): its observations are in
force, and each cover that it names is witnessed or still stands. They lead from each literal of a base
observation it names and of a ground that links to its item (`RecordedTheorem.linking`), on that
premise's boundary, to each literal of its item on its own. -/
def theoremLinks (σ : State N) (r : Refinement N) (t : RecordedTheorem N) : List (LinkBlock N) :=
  bif memB t.b σ.alg.bounds && t.inForce (σ.loosened r) then
    t.bases.map (fun o => ⟨o.b, o.item.lits o.p, t.b, t.item.lits t.p⟩) ++
      (t.linking σ.alg).map fun g => ⟨g.b, g.item.lits g.p, t.b, t.item.lits t.p⟩
  else []

/-- The links of `Σ` in what the reading `w` finds possible (CORE-22), those of a reflection
item excepted, which start from `δ` (`linkStart`). -/
def linkEdges (σ : State N) (r : Refinement N) (w : GateRead N) : List (LinkBlock N) :=
  σ.alg.bounds.flatMap (linksOn σ w.items.all w.possible) ++ σ.theorems.flatMap (theoremLinks σ r)

/-- One round of reachability: the nodes that a move or a link takes a member of `S` to, each once. -/
def linkStep (σ : State N) (r : Refinement N) (E : List (LinkBlock N)) (S : List (LinkNode N)) :
    List (LinkNode N) :=
  addNew S (S.flatMap (linkMoves σ r) ++
    E.flatMap fun e => bif e.prem.any (fun l => memB (e.src, l) S) then e.concl.map (e.dst, ·) else [])

/-- The nodes reachable from `S`. A shortest path uses no block twice and makes at most as many moves
between two as there are boundaries, which bounds the rounds; the check does not rest on the bound
(`linkNotClosed`). -/
def linkClosure (σ : State N) (r : Refinement N) (E : List (LinkBlock N)) (S : List (LinkNode N)) :
    List (LinkNode N) :=
  loop (linkStep σ r E) ((E.length + 1) * (σ.alg.bounds.length + 1)) S

/-- One round of what `δ` touches (CORE-22, item 3), a set of literals without signs and boundaries:
with a literal, each one that a link leads to from there, the other literals of every tracked or
queried item that carries it, those that a proof introduces included, and the literals of every
reflection item of `U` that judges an item that
carries it. A move keeps the literal, so it adds none. -/
def touchStep (σ : State N) (Q U : List (Item N)) (E : List (LinkBlock N)) (T : List (LitAtom N)) :
    List (LitAtom N) :=
  addNew T (
    (E.flatMap fun e => bif e.prem.any (fun l => memB l.2 T) then e.concl.map (·.2) else []) ++
    ((σ.withOwn.tracked ++ Q).flatMap fun a => bif a.litAtoms.any (memB · T) then a.litAtoms else []) ++
    U.flatMap fun a =>
      bif a.judged.any (fun t => t.litAtoms.any (memB · T)) then a.litAtoms else [])

/-- What a set of literals touches; the check does not rest on the number of rounds
(`linkNotClosed`). -/
def touchClosure (σ : State N) (Q U : List (Item N)) (E : List (LinkBlock N)) (T : List (LitAtom N)) :
    List (LitAtom N) :=
  loop (touchStep σ Q U E) (E.length + (σ.withOwn.tracked ++ Q).length + U.length + 1) T

/-- The reflection item `a` has a stage that lies ahead: no pair of `σ.reflectionLinks` holds it. For
one whose stage has closed there is always a pair, since a literal of the item it judges touches that
item at every stage, itself being the literal. -/
def State.liesAhead (σ : State N) (a : Item N) : Bool :=
  a.staged && !σ.reflectionLinks.any fun x => decide (x.2 = a)

/-- A literal of `δ` touched, at the stage of the reflection item `a`, what `a` judges
(`State.reflectionLinks`). -/
def State.closedLink (σ : State N) (δ a : Item N) : Bool :=
  a.staged && (δ.lits .pos).any fun l => σ.reflectionLinks.any fun x => decide (x.1 = l ∧ x.2 = a)

/-- The reflection item `a` links by what `δ` touches in the present state: its stage lies ahead, or no act
of the evidence has closed it (CORE-23). -/
def State.linksHere (σ : State N) (r : Refinement N) (a : Item N) : Bool :=
  σ.liesAhead a || (a.staged && memB a (σ.gate r).unclosed)

/-- The reflection items of `U` that `δ` has a link to: of a stage that has closed, by the links of that
stage; of one that links here, when `δ` touches, by the set `T`, a literal of the item it judges. -/
def linkedReflections (σ : State N) (r : Refinement N) (U : List (Item N)) (δ : Item N)
    (T : List (LitAtom N)) : List (Item N) :=
  U.filter fun a =>
    σ.closedLink δ a || (σ.linksHere r a && a.judged.any fun t => t.litAtoms.any (memB · T))

/-- The nodes a path starts from: each literal of `+δ` on every boundary, and each literal, of either
sign, of a reflection item that `δ` has a link to, on every boundary. -/
def linkStart (σ : State N) (δ : Item N) (Rs : List (Item N)) : List (LinkNode N) :=
  σ.alg.bounds.flatMap fun d =>
    (δ.lits .pos ++ Rs.flatMap fun a => a.lits .pos ++ a.lits .neg).map (d, ·)

/-- The literals that `δ` touches at the start: its own, and those of the reflections of a closed stage
that it has a link to. -/
def touchStart (σ : State N) (U : List (Item N)) (δ : Item N) : List (LitAtom N) :=
  δ.litAtoms ++ (U.filter (σ.closedLink δ)).flatMap Item.litAtoms

/-- M1(i), direct: `δ` names the target relation. -/
def m1iDirectRefusal (r : Refinement N) : Option (Refusal N) :=
  bif memB r.target r.criterion.relations then some .circularDirect else none

/-- M1(i), indirect: a path of links leads from a signed literal of `δ`, on some
boundary, to a signed literal of the universal on `B'` (CORE-22); and the default-deny refusal when
the set of what `δ` touches or of what it reaches has not closed. `w` is the reading with
`Refinement.bindQuery`. -/
def m1iRefusal (σ : State N) (r : Refinement N) (w : GateRead N) : Option (Refusal N) :=
  let Q := r.bindQuery σ.alg
  let U := w.items.all
  let E := linkEdges σ r w
  let T := touchClosure σ Q U E (touchStart σ U r.criterion)
  let R := linkClosure σ r E (linkStart σ r.criterion (linkedReflections σ r U r.criterion T))
  bif U.any (σ.linksHere r) && !subB (touchStep σ Q U E T) T then some .linkNotClosed
  else bif !subB (linkStep σ r E R) R then some .linkNotClosed
  else bif (r.universal.lits .pos).any (fun l => memB (r.dst, l) R) then some .circularLink
  else none

/-- M1(ii): every handle `δ` names lies in `Dom(B)` and is not contingent in `B`. -/
def m1iiRefusal (A : BoundaryAlgebra N) (r : Refinement N) : Option (Refusal N) :=
  let foreign := r.criterion.handles.any fun h => !memB h (A.handles r.src)
  let contingent := r.criterion.handles.any fun h => memB h (A.handles r.src) && A.contingent r.src h
  bif foreign || contingent then some (.namesHandle foreign contingent) else none

/-- M1(iii), when a contingent handle is excised: `B'` is not empty, no surviving handle possibly carries
`Live -δ`, and some surviving handle certainly carries `Live +δ` while nothing possible speaks against its
`A(s)`, no `-` record and no conflict there or below, all on `B`. -/
def m1iiiRefusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  let A := σ.alg
  bif !(A.handles r.src).any (fun h => A.contingent r.src h && !memB h (A.handles r.dst)) then none
  else bif (A.handles r.dst).isEmpty then some .vacuousExcision
  else withRead σ r (r.probes A) fun w =>
    bif (r.survivors A).any (fun h => hasLive w.possible r.src .neg (r.inst h)) then some .survivorExcluded
    else bif (r.survivors A).any (fun h =>
        (r.targetInst h).all (fun a =>
          !hasRecord w.possible r.src .neg a && !obstructed w.possible r.src a) &&
        hasLive w.certain r.src .pos (r.inst h))
      then none
    else some .noWitness

/-- M1(iv), domain binding: a handle of `Dom(B)` that `B'` leaves out certainly carries `Live -δ` on `B`,
and one that it keeps does not possibly carry it. `w` is the reading with `Refinement.bindQuery`. -/
def m1ivRefusal (A : BoundaryAlgebra N) (r : Refinement N) (w : GateRead N) : Option (Refusal N) :=
  (A.handles r.src).findSome? fun h =>
    bif (bif memB h (A.handles r.dst) then hasLive w.possible r.src .neg (r.inst h)
      else !hasLive w.certain r.src .neg (r.inst h)) then some (.unbound h) else none

/-- **The `M1 + M2` check** (item 7): the first reason, in the kernel's order, why
`RefineBoundary` refuses `r` in `σ`, or `none` when every condition holds. -/
def m1m2Refusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  (preRefusal σ.alg r).orElse fun _ =>
    (parentsRefusal σ r).orElse fun _ =>
      withValues σ [r.universal] fun before =>
        withRead σ r [r.universal] fun claimed =>
          (m2Refusal r (statusOf before r.src r.universal.canon) claimed).orElse fun _ =>
            (m1iDirectRefusal r).orElse fun _ =>
              withRead σ r (r.bindQuery σ.alg) fun binding =>
                (m1iRefusal σ r binding).orElse fun _ =>
                  (m1iiRefusal σ.alg r).orElse fun _ =>
                    (m1iiiRefusal σ r).orElse fun _ =>
                      m1ivRefusal σ.alg r binding

/-- `RefineBoundary` admits `r` in `σ`. -/
def m1m2 (σ : State N) (r : Refinement N) : Bool := (m1m2Refusal σ r).isNone

/-- The verdict of the check, as the kernel reports it. -/
def m1m2Verdict (σ : State N) (r : Refinement N) : Verdict :=
  match m1m2Refusal σ r with
  | none => .admitted
  | some e => e.verdict

/-- `RefineBoundary(B → B')` for `r`: the request joins the admitted refinements; nothing else
changes, and no item becomes tracked. -/
def State.refine (σ : State N) (r : Refinement N) : State N :=
  { σ with refinements := σ.refinements ++ [r] }

/-- The handles of `Dom(B')` whose `δ` is `Live -` on `B` in `X`. -/
def Refinement.owedIn (X : List (PiAtom N)) (A : BoundaryAlgebra N) (r : Refinement N) : List N :=
  (A.handles r.dst).filter fun v => hasLive X r.src .neg (r.inst v)

/-- The revision obligations of the record `r` (item 7, M1(iv)): the handles `v ∈ Dom(B')` for which
`Live -δ(v)` is possible on `B` (CORE-23), or why they cannot be read. A refinement tracks nothing, so
`r` is read with its universal and every `δ(h)` queried (`Refinement.bindQuery`). While a refinement
target has more than one parent there is nothing to read them by, and the read is refused. -/
def State.keptOf (σ : State N) (r : Refinement N) : Except (Refusal N) (List N) :=
  match parentsRefusal σ r with
  | some e => .error e
  | none =>
    match readFor σ r (r.bindQuery σ.alg) with
    | .error e => .error e
    | .ok w => .ok (r.owedIn w.possible σ.alg)

/-- The revision obligations of the record `r`, none while they cannot be read (`State.keptOf` says
why). -/
def State.owed (σ : State N) (r : Refinement N) : List N :=
  match σ.keptOf r with
  | .error _ => []
  | .ok vs => vs

/-- The revision obligations against the admitted refinements: `(r, v)` for every `v` that `r` owes a
revision on, and none for an `r` whose obligations cannot be read (`State.owed`). -/
def refinementObligations (σ : State N) : List (Refinement N × N) :=
  σ.refinements.flatMap fun r => (σ.owed r).map (r, ·)

/-! ## Standing admissibility -/

/-- Two records are of one request. The kernel's key (`recordedRequestKey`) is the source and
target boundaries, the universal, the target relation, the criterion and its variable; Lean's
`Refinement` holds exactly these, the variable absorbed by the locally nameless criterion, so
the key is equality of records. Lean cannot tell α-variants apart, which the kernel's key does.
This is the one definition that a key up to α-renaming would change. -/
def Refinement.sameRequest (r r' : Refinement N) : Bool := decide (r = r')

/-- `Σ ∖ r`: `σ` with every record of `r`'s request erased. -/
def State.unrefine (σ : State N) (r : Refinement N) : State N :=
  { σ with refinements := σ.refinements.filter fun r' => !r'.sameRequest r }

/-- The standing refusal of the record `r` in `σ` (standing admissibility, item 7): the refusal
its request would now get from the `M1 + M2` check, read on `σ ∖ r`; `none` while every
admission guard still holds. A record is read by no evaluation, so it is the refusal on `σ` itself
(`standingRefusal_eq`). -/
def standingRefusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  m1m2Refusal (σ.unrefine r) r

/-- The standing obligations of `σ` (the kernel's `standingObligations`): every record whose
standing refusal is not `none`, with that refusal, in record order. Entries are per record, so a
request recorded twice is listed twice. -/
def standingObligations (σ : State N) : List (Refinement N × Refusal N) :=
  σ.refinements.filterMap fun r => (standingRefusal σ r).map (r, ·)

/-! ## Narrowing provenance -/

/-- `u[B']`: the universal `∀(x : B) A(x)` with its domain replaced by `B'`, its body and
constraint kept. Any other item is returned unchanged, for totality only: the sort check refuses
every request whose universal is no `∀` over `B`. -/
def Item.withDomain (u : Item N) (d : N) : Item N :=
  match u with
  | .quant .all _ body => .quant .all d body
  | .quantC .all _ body γ => .quantC .all d body γ
  | _ => u

/-- The provenance slot of a record, `(B', u[B'])`. -/
def Refinement.provSlot (r : Refinement N) : N × Item N := (r.dst, r.universal.withDomain r.dst)

/-- The narrowing provenance of the slot `(b, a)` (the kernel's `narrowingProvenanceOf`): for
every record whose provenance slot is `(b, a)`, items compared up to `canon`, in record order
and duplicates kept, the record, its standing refusal and the handles it owes a revision on
(none while they cannot be read, `State.owed`). It changes no status: `Π(Σ)` reads no part of it. -/
def narrowingProvenance (σ : State N) (b : N) (a : Item N) :
    List (Refinement N × Option (Refusal N) × List N) :=
  (σ.refinements.filter fun r =>
      decide (r.provSlot.1 = b) && decide (r.provSlot.2.canon = a.canon)).map
    fun r => (r, standingRefusal σ r, σ.owed r)

end Check

/-! ## Downstream states -/

/-- A change of the boundary algebra that a `Declare` or a `WitnessCover` can make: `𝔅(Σ)`, every
domain and `⊑` only grow (item 6: a declared domain never changes, and `Dom(⊤_B)` grows with a new
boundary; item 4: a registered meet adds refinement); the covers, the judgment of witnessed covers,
the overlaps, the native relations and the kinds of handles may change in any way. -/
structure BoundaryAlgebra.Grows (A A' : BoundaryAlgebra N) : Prop where
  bounds : ∀ b ∈ A.bounds, b ∈ A'.bounds
  handles : ∀ b, ∀ h ∈ A.handles b, h ∈ A'.handles b
  refines : ∀ b b', A.refines b b' = true → A'.refines b b' = true

section Steps

variable [DecidableEq N] [Ord N]

/-- One transition of item 7 (and the recording of a theorem, item 12), from `σ` to the state it
gives. `declare` sets the registry and marks `ts` as refinement targets; no transition takes a mark
away. `reflect` stands for the values and the links that the stage a transition starts gives the
stage-indexed reflections, and for the data of the gate at that stage, which Lean takes as data of
`Σ`. -/
inductive Step : State N → State N → Prop where
  | observe (σ : State N) (o : Observation N) : Step σ (σ.observe o)
  | retract (σ : State N) (i : Nat) : Step σ (σ.retract i)
  | withdraw (σ : State N) (c : Constraint N) : Step σ (σ.withdraw c)
  | refine (σ : State N) (r : Refinement N) (h : m1m2 σ r = true) : Step σ (σ.refine r)
  | constrain (σ : State N) (c : Incompatibility N) :
      Step σ { σ with incompatibilities := σ.incompatibilities ++ [c] }
  | collapse (σ : State N) (c : Collapse N) : Step σ { σ with collapses := σ.collapses ++ [c] }
  | close (σ : State N) (d : N) : Step σ { σ with closed := σ.closed ++ [d] }
  | closeSlot (σ : State N) (d : N) (u : Item N) :
      Step σ { σ with slotClosed := σ.slotClosed ++ [(d, u)] }
  | declare (σ : State N) (A' : BoundaryAlgebra N) (ts : List N) (h : σ.alg.Grows A') :
      Step σ { σ with alg := A', targets := σ.targets ++ ts }
  | recordTheorem (σ : State N) (t : RecordedTheorem N) :
      Step σ { σ with theorems := σ.theorems ++ [t] }
  | reflect (σ : State N) (vs : List (Pol × Item N)) (ls : List (Lit N × Item N))
      (gs : Refinement N → Gate N) :
      Step σ { σ with reflections := vs, reflectionLinks := ls, gate := gs }

/-- `σ'` is downstream of `σ`: reached by finitely many transitions. -/
inductive Reach : State N → State N → Prop where
  | refl (σ : State N) : Reach σ σ
  | tail {σ σ' σ'' : State N} : Reach σ σ' → Step σ' σ'' → Reach σ σ''

end Steps

end ULFormal.Pi
