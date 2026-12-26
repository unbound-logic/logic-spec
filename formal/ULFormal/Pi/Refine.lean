import ULFormal.Pi.MT6

/-!
# `RefineBoundary` and its admission check

The transition `RefineBoundary(B → B' = B ⊓ [δ])` of `spec/core.md` §2 item 7, its record in `Σ`,
the `M1 + M2` check that admits or refuses it, the revision obligations against an admitted
refinement, and the transitions that reach a downstream state.

* **The transition.** As in the kernel (`refineBoundary` in `src/engine.ts`), `B'` is a boundary
  that a `Declare` has declared before; `RefineBoundary` does not change the boundary algebra.
  `State.refine` keeps the request (`State.refinements`) and tracks nothing (CORE-18); it adds no
  observation and no constraint. That `B'` is `B ⊓ [δ]` is what the check verifies: `B' ⊑ B` and
  `B' ≠ ⊥_B`, a strict excision, and `Dom(B') = {h ∈ Dom(B) : ¬Live -δ(h)}` (M1(iv)), the last under
  the domain monotonicity of item 6.
* **The check.** `m1m2Refusal σ r` gives the first reason, in the kernel's order, why the request
  `r` is refused, and `none` only after its last condition (default-deny); `m1m2 σ r` admits when it
  gives none. Every `Live`, `Collision` and status it reads comes from the well-founded model of
  `Π(Σ)` that `evalPi` and `wfs` compute, with the kernel's query sets: `[u]` for M2, `u` with
  `δ(h)` of every `h ∈ Dom(B)` for M1(i) and M1(iv), and `u` with `δ(s)` and `A(s)` of every
  surviving handle `s` for M1(iii); an error of `evalPi` refuses. M1(i) follows the links of
  CORE-22 between pairs of a boundary and a signed literal (`linkEdges`): from each literal of `+δ`, on
  every boundary, it grows the set of the pairs that a path reaches, and refuses when that set holds a
  literal of `+u` on `B'`. A reflection whose stage lies ahead is a link when `δ` touches what it
  judges, by a set of literals without signs and boundaries (`touchStep`); for one of a stage that has
  closed, that is data of `Σ` (`State.reflectionLinks`). Both sets are grown by rounds and the check
  refuses unless they have closed (`linkNotClosed`), so that no fuel can cut a path short. M1(ii) reads the free handles of
  `δ` (`Item.handles`) against `Dom(B)` and the algebra's judgment `contingent B`.
* **Obligations.** `refinementObligations σ` lists `(r, v)` for every admitted refinement `r` and
  every `v ∈ Dom(B')` with `Live -δ(v)` on `B`, each `r` read with the query set of M1(iv).
* **Downstream.** `Step` has one constructor per transition of item 7 (`Observe±`, `Retract`,
  `Withdraw`, an admitted `RefineBoundary`, `Constrain` of an incompatibility or a collapse,
  `CloseDomain`, and `Declare` with `WitnessCover`, which change the algebra behind its interface),
  one for recording a theorem (item 12), and one for the reflection values and the reflection links
  that a new stage gives.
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
  /-- An evaluation the check needs is an error of `evalPi`. -/
  | evalError (e : PiError N)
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

/-- The query set of M1(iii): the universal, and `δ(s)` and `A(s)` of every surviving handle. -/
def Refinement.probes (A : BoundaryAlgebra N) (r : Refinement N) : List (Item N) :=
  r.universal :: (r.survivors A).flatMap fun h => r.inst h :: r.targetInst h

/-- The query set of M1(i) and M1(iv), and of the revision obligations of an admitted refinement: the
universal and `δ(h)` of every `h ∈ Dom(B)`, for the algebra `A` read. The refinement tracks none of
them. -/
def Refinement.bindQuery (A : BoundaryAlgebra N) (r : Refinement N) : List (Item N) :=
  r.universal :: (A.handles r.src).map r.inst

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

/-- M2: the universal is `Excluded` or in `Collision` on `B`. -/
def m2Refusal (r : Refinement N) (w : PiValues N) : Option (Refusal N) :=
  let s := statusOf w r.src r.universal.canon
  bif s.refuted then none else some (.notRefuted s)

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
for every `D'` with a witnessed cover that `D` is a cell of (Cover-Gluing, `∨` by cover). -/
def linkMoves (A : BoundaryAlgebra N) (n : LinkNode N) : List (LinkNode N) :=
  (A.bounds.filter fun d => A.refines d n.1 || (A.covers d).any (memB n.1 ·)).map (·, n.2)

/-- The links on a boundary `D` (CORE-22, item 2), in the values `w`, with the items of `U`: from `+A`
to `+C` for a conditional `A → C` that is `Live +` on `D`; from `+S` to `+A` for a universal with the
constraint `S` and the body `A` that is `Live +` on `D`; from `+A` to `-C` and from `+C` to `-A` for an
incompatibility `A ⊥ C` registered on `D` or above; and from `+≈_E`, with `D ⊑ E`, to the literal of
each relational atom native to `E` that is `Live` on `D`, with the sign it is `Live` with. -/
def linksOn (σ : State N) (U : List (Item N)) (w : PiValues N) (d : N) : List (LinkBlock N) :=
  (U.flatMap fun a =>
      match a with
      | .imp x c => bif liveIn w d .pos (.imp x c) then [⟨d, x.lits .pos, d, c.lits .pos⟩] else []
      | .quantC .all e body δ =>
        bif liveIn w d .pos (.quantC .all e body δ) then [⟨d, δ.lits .pos, d, body.lits .pos⟩] else []
      | _ => []) ++
    (σ.incompatibilities.filter fun c => σ.alg.refines d c.b).flatMap (fun c =>
      [⟨d, c.left.lits .pos, d, c.right.lits .neg⟩, ⟨d, c.right.lits .pos, d, c.left.lits .neg⟩]) ++
    (σ.alg.bounds.filter fun e => σ.alg.refines d e).map fun e =>
      ⟨d, [(.pos, .eqv e)], d, U.flatMap fun a =>
        match a with
        | .atom rel roles =>
          bif σ.alg.native e rel then
            (pols.filter fun p => liveIn w d p (.atom rel roles)).map fun p => (p, .rel rel)
          else []
        | _ => []⟩

/-- The links of a recorded theorem in force (CORE-22, item 3): from each literal of a base observation
it names and of a ground it requires, on that premise's boundary, to each literal of its item on its
own. -/
def theoremLinks (σ : State N) (t : RecordedTheorem N) : List (LinkBlock N) :=
  bif memB t.b σ.alg.bounds && t.inForce σ then
    t.bases.map (fun o => ⟨o.b, o.item.lits o.p, t.b, t.item.lits t.p⟩) ++
      t.grounds.map fun g => ⟨g.b, g.item.lits g.p, t.b, t.item.lits t.p⟩
  else []

/-- The links of `Σ` in the values `w` of `Π(Σ)` for the query `Q` (CORE-22), those of a reflection
item excepted, which start from `δ` (`linkStart`). -/
def linkEdges (σ : State N) (Q : List (Item N)) (w : PiValues N) : List (LinkBlock N) :=
  σ.alg.bounds.flatMap (linksOn σ (univ σ Q) w) ++ σ.theorems.flatMap (theoremLinks σ)

/-- One round of reachability: the nodes that a move or a link takes a member of `S` to, each once. -/
def linkStep (A : BoundaryAlgebra N) (E : List (LinkBlock N)) (S : List (LinkNode N)) :
    List (LinkNode N) :=
  addNew S (S.flatMap (linkMoves A) ++
    E.flatMap fun e => bif e.prem.any (fun l => memB (e.src, l) S) then e.concl.map (e.dst, ·) else [])

/-- The nodes reachable from `S`. A shortest path uses no block twice and makes at most as many moves
between two as there are boundaries, which bounds the rounds; the check does not rest on the bound
(`linkNotClosed`). -/
def linkClosure (A : BoundaryAlgebra N) (E : List (LinkBlock N)) (S : List (LinkNode N)) :
    List (LinkNode N) :=
  loop (linkStep A E) ((E.length + 1) * (A.bounds.length + 1)) S

/-- One round of what `δ` touches (CORE-22, item 3), a set of literals without signs and boundaries:
with a literal, each one that a link leads to from there, the other literals of every tracked or
queried item that carries it, and the literals of every reflection item that judges an item that
carries it. A move keeps the literal, so it adds none. -/
def touchStep (σ : State N) (Q : List (Item N)) (E : List (LinkBlock N)) (T : List (LitAtom N)) :
    List (LitAtom N) :=
  addNew T (
    (E.flatMap fun e => bif e.prem.any (fun l => memB l.2 T) then e.concl.map (·.2) else []) ++
    ((σ.tracked ++ Q).flatMap fun a => bif a.litAtoms.any (memB · T) then a.litAtoms else []) ++
    (univ σ Q).flatMap fun a =>
      bif a.judged.any (fun t => t.litAtoms.any (memB · T)) then a.litAtoms else [])

/-- What a set of literals touches; the check does not rest on the number of rounds
(`linkNotClosed`). -/
def touchClosure (σ : State N) (Q : List (Item N)) (E : List (LinkBlock N)) (T : List (LitAtom N)) :
    List (LitAtom N) :=
  loop (touchStep σ Q E) (E.length + (σ.tracked ++ Q).length + (univ σ Q).length + 1) T

/-- The reflection item `a` has a stage that lies ahead: no pair of `σ.reflectionLinks` holds it. For
one whose stage has closed there is always a pair, since a literal of the item it judges touches that
item at every stage, itself being the literal. -/
def State.liesAhead (σ : State N) (a : Item N) : Bool :=
  a.staged && !σ.reflectionLinks.any fun x => decide (x.2 = a)

/-- A literal of `δ` touched, at the stage of the reflection item `a`, what `a` judges
(`State.reflectionLinks`). -/
def State.closedLink (σ : State N) (δ a : Item N) : Bool :=
  a.staged && (δ.lits .pos).any fun l => σ.reflectionLinks.any fun x => decide (x.1 = l ∧ x.2 = a)

/-- The reflection items that `δ` has a link to: of a stage that has closed, by the links of that stage;
of one that lies ahead, when `δ` touches, by the set `T`, a literal of the item it judges. -/
def linkedReflections (σ : State N) (Q : List (Item N)) (δ : Item N) (T : List (LitAtom N)) :
    List (Item N) :=
  (univ σ Q).filter fun a =>
    σ.closedLink δ a || (σ.liesAhead a && a.judged.any fun t => t.litAtoms.any (memB · T))

/-- The nodes a path starts from: each literal of `+δ` on every boundary, and each literal, of either
sign, of a reflection item that `δ` has a link to, on every boundary. -/
def linkStart (σ : State N) (δ : Item N) (Rs : List (Item N)) : List (LinkNode N) :=
  σ.alg.bounds.flatMap fun d =>
    (δ.lits .pos ++ Rs.flatMap fun a => a.lits .pos ++ a.lits .neg).map (d, ·)

/-- The literals that `δ` touches at the start: its own, and those of the reflections of a closed stage
that it has a link to. -/
def touchStart (σ : State N) (Q : List (Item N)) (δ : Item N) : List (LitAtom N) :=
  δ.litAtoms ++ ((univ σ Q).filter (σ.closedLink δ)).flatMap Item.litAtoms

/-- M1(i): `δ` names the target relation, or a path of links leads from a signed literal of `δ`, on some
boundary, to a signed literal of the universal on `B'` (CORE-22); and the default-deny refusal when
the set of what `δ` touches or of what it reaches has not closed. -/
def m1iRefusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  bif memB r.target r.criterion.relations then some .circularDirect
  else
    let Q := r.bindQuery σ.alg
    withValues σ Q fun w =>
      let E := linkEdges σ Q w
      let T := touchClosure σ Q E (touchStart σ Q r.criterion)
      let R := linkClosure σ.alg E (linkStart σ r.criterion (linkedReflections σ Q r.criterion T))
      bif (univ σ Q).any σ.liesAhead && !subB (touchStep σ Q E T) T then some .linkNotClosed
      else bif !subB (linkStep σ.alg E R) R then some .linkNotClosed
      else bif (r.universal.lits .pos).any (fun l => memB (r.dst, l) R) then some .circularLink
      else none

/-- M1(ii): every handle `δ` names lies in `Dom(B)` and is not contingent in `B`. -/
def m1iiRefusal (A : BoundaryAlgebra N) (r : Refinement N) : Option (Refusal N) :=
  let foreign := r.criterion.handles.any fun h => !memB h (A.handles r.src)
  let contingent := r.criterion.handles.any fun h => memB h (A.handles r.src) && A.contingent r.src h
  bif foreign || contingent then some (.namesHandle foreign contingent) else none

/-- M1(iii), when a contingent handle is excised: `B'` is not empty, no surviving handle carries
`Live -δ`, and some surviving handle whose `A(s)` is not refuted carries `Live +δ`, all on `B`. -/
def m1iiiRefusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  let A := σ.alg
  bif !(A.handles r.src).any (fun h => A.contingent r.src h && !memB h (A.handles r.dst)) then none
  else bif (A.handles r.dst).isEmpty then some .vacuousExcision
  else withValues σ (r.probes A) fun w =>
    bif (r.survivors A).any (fun h => liveIn w r.src .neg (r.inst h)) then some .survivorExcluded
    else bif (r.survivors A).any (fun h =>
        (r.targetInst h).all (fun a => !(statusOf w r.src a).refuted) && liveIn w r.src .pos (r.inst h))
      then none
    else some .noWitness

/-- M1(iv), domain binding: a handle of `Dom(B)` is kept in `B'` exactly when `δ` of it is not
`Live -` on `B`. -/
def m1ivRefusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  withValues σ (r.bindQuery σ.alg) fun w =>
    (σ.alg.handles r.src).findSome? fun h =>
      bif memB h (σ.alg.handles r.dst) != liveIn w r.src .neg (r.inst h) then none else some (.unbound h)

/-- **The `M1 + M2` check** (item 7): the first reason, in the kernel's order, why
`RefineBoundary` refuses `r` in `σ`, or `none` when every condition holds. -/
def m1m2Refusal (σ : State N) (r : Refinement N) : Option (Refusal N) :=
  (preRefusal σ.alg r).orElse fun _ =>
    withValues σ [r.universal] fun w =>
      (m2Refusal r w).orElse fun _ =>
        (m1iRefusal σ r).orElse fun _ =>
          (m1iiRefusal σ.alg r).orElse fun _ =>
            (m1iiiRefusal σ r).orElse fun _ =>
              m1ivRefusal σ r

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

/-- The revision obligations against the admitted refinements (item 7, M1(iv)): `(r, v)` for every
`v ∈ Dom(B')` whose `δ(v)` is `Live -` on `B`. A refinement tracks nothing, so each `r` is read with
its universal and every `δ(h)` queried (`Refinement.bindQuery`). -/
def refinementObligations (σ : State N) : List (Refinement N × N) :=
  σ.refinements.flatMap fun r =>
    match evalPi σ (r.bindQuery σ.alg) with
    | .error _ => []
    | .ok P =>
      let w := wfs P
      ((σ.alg.handles r.dst).filter fun v => liveIn w r.src .neg (r.inst v)).map fun v => (r, v)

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

/-- The handles of `Dom(B')` whose `δ` is `Live -` on `B` in `w`: the obligations that
`refinementObligations` lists for one record. -/
def Refinement.owedIn (w : PiValues N) (A : BoundaryAlgebra N) (r : Refinement N) : List N :=
  (A.handles r.dst).filter fun v => liveIn w r.src .neg (r.inst v)

/-- The narrowing provenance of the slot `(b, a)` (the kernel's `narrowingProvenanceOf`): for
every record whose provenance slot is `(b, a)`, items compared up to `canon`, in record order
and duplicates kept, the record, its standing refusal and the handles it owes a revision on. It
changes no status: `Π(Σ)` reads no part of it. -/
def narrowingProvenance (σ : State N) (b : N) (a : Item N) :
    List (Refinement N × Option (Refusal N) × List N) :=
  let owed : Refinement N → List N := fun r =>
    match evalPi σ (r.bindQuery σ.alg) with
    | .error _ => []
    | .ok P => r.owedIn (wfs P) σ.alg
  (σ.refinements.filter fun r =>
      decide (r.provSlot.1 = b) && decide (r.provSlot.2.canon = a.canon)).map
    fun r => (r, standingRefusal σ r, owed r)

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
gives. `reflect` stands for the values and the links that the stage a transition starts gives the
stage-indexed reflections, which Lean takes as data of `Σ`. -/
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
  | declare (σ : State N) (A' : BoundaryAlgebra N) (h : σ.alg.Grows A') : Step σ { σ with alg := A' }
  | recordTheorem (σ : State N) (t : RecordedTheorem N) :
      Step σ { σ with theorems := σ.theorems ++ [t] }
  | reflect (σ : State N) (vs : List (Pol × Item N)) (ls : List (Lit N × Item N)) :
      Step σ { σ with reflections := vs, reflectionLinks := ls }

/-- `σ'` is downstream of `σ`: reached by finitely many transitions. -/
inductive Reach : State N → State N → Prop where
  | refl (σ : State N) : Reach σ σ
  | tail {σ σ' σ'' : State N} : Reach σ σ' → Step σ' σ'' → Reach σ σ''

end Steps

end ULFormal.Pi
