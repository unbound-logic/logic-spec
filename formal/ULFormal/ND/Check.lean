import ULFormal.Pi.Program

/-!
# The proof checker, as an executable model

`src/deduction.ts` checks natural-deduction derivations of `UL-Core`, `UL-Minimal` and
`UL-Intuitionistic` (`spec/core.md` §3 items 10–12, §4 item 13). This module is a model of it:

* `Proof` has the 21 kinds of `ProofNode`, over the locally nameless items of `Pi/Item.lean`. A
  cover rule's list of cells is a chain of `ccons` ending in `cnil`, so that `Proof` is neither
  nested nor mutual; a chain standing where a derivation is expected is refused (`typeMismatch`),
  as no `ProofNode` can be one.
* `Env` is everything the checker reads from `Σ` and the boundary system, as data the kernel
  supplies per derivation: declared boundaries, refinement, meets, witnessed covers, admissible
  terms, native relations, handles, the `Live` grounds of the snapshot taken with the cited items,
  the values of reflections at their stages, and the mode flags.
* `check` is `verifyNode`, `verify` is `verifyDerivation` and `admitDerivation` is
  `admitVerifiedDerivation`, with the kernel's refusals in the kernel's order.

The comparison in `test/formal/lean-pi.ts` (`pieval derivations`) tests, without proving, that
`verify` and `admitDerivation` decide as the kernel does.

**Items.** An instance `A(t)` is `Item.open`, so no renaming is needed, and two items are the same
when their `Item.canon` forms are equal, as `alphaKey` compares them. Lists of base identifiers and
of grounds are appended where the kernel merges them into sets; the comparison reads them as sets.

**Known difference.** The kernel's freshness test for `∀I` and `∃E` also counts the names of the
template's bound variables (`collectAllIdentifiers`); a locally nameless item has none. So the
model accepts an eigenvariable spelled like a bound variable, which the kernel refuses. Every claim
proved of the model's accepted derivations holds a fortiori of the kernel's; the comparison skips
and counts those cases.
-/

namespace ULFormal.Pi

variable {N : Type}

/-! ## Items -/

/-- The handles of a term. -/
def Term.fvars : Term N → List N
  | .fvar h => [h]
  | .bvar _ => []

/-- The free handles of an item, those inside reflections included (`collectHandles`). -/
def Item.fvars : Item N → List N
  | .atom _ roles => roles.flatMap fun x => x.2.fvars
  | .bot => []
  | .equiv _ l r => l.fvars ++ r.fvars
  | .flip a => a.fvars
  | .and a c => a.fvars ++ c.fvars
  | .or a c => a.fvars ++ c.fvars
  | .imp a c => a.fvars ++ c.fvars
  | .quant _ _ body => body.fvars
  | .quantC _ _ body δ => body.fvars ++ δ.fvars
  | .refl _ _ _ _ t => t.fvars
  | .ref _ => []

/-- The free handles inside the reflections of an item (`reflectionNamesScopedVar`). -/
def Item.reflFvars : Item N → List N
  | .flip a => a.reflFvars
  | .and a c => a.reflFvars ++ c.reflFvars
  | .or a c => a.reflFvars ++ c.reflFvars
  | .imp a c => a.reflFvars ++ c.reflFvars
  | .quant _ _ body => body.reflFvars
  | .quantC _ _ body δ => δ.reflFvars ++ body.reflFvars
  | .refl _ _ _ _ t => t.fvars
  | _ => []

/-- The quantified item of a quantifier rule. -/
def mkQ (k : QKind) (d : N) (body : Item N) : Option (Item N) → Item N
  | none => .quant k d body
  | some δ => .quantC k d body δ

/-- Domain, body and constraint of a quantified item of kind `k`. -/
def Item.asQ (k : QKind) : Item N → Option (N × Item N × Option (Item N))
  | .quant k' d body => if k' = k then some (d, body, none) else none
  | .quantC k' d body δ => if k' = k then some (d, body, some δ) else none
  | _ => none

def Item.asImp : Item N → Option (Item N × Item N)
  | .imp a c => some (a, c)
  | _ => none

def Item.asAnd : Item N → Option (Item N × Item N)
  | .and a c => some (a, c)
  | _ => none

def Item.asOr : Item N → Option (Item N × Item N)
  | .or a c => some (a, c)
  | _ => none

def Item.asFlip : Item N → Option (Item N)
  | .flip a => some a
  | _ => none

def Item.asEquiv : Item N → Option (N × Term N × Term N)
  | .equiv d l r => some (d, l, r)
  | _ => none

def Item.asAtom : Item N → Option (N × List (N × Term N))
  | .atom rel roles => some (rel, roles)
  | _ => none

/-- A stage-indexed reflection `Refl_k@Σ_t(J)`, the only item `refl-intro` takes. -/
def Item.isStagedRefl : Item N → Bool
  | .refl _ (some _) _ _ _ => true
  | _ => false

end ULFormal.Pi

namespace ULFormal.ND

open ULFormal.Pi

/-- The deductive tier: `UL-Core`, `UL-Minimal` or `UL-Intuitionistic`. -/
inductive Mode where
  | core
  | min
  | int
  deriving DecidableEq, Repr

/-- The side of `∧E` and `∨I`. -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- The direction of `equiv-subst`. -/
inductive Dir where
  | ltr
  | rtl
  deriving DecidableEq, Repr

/-- The refusals of `ProofViolation`, in its order. `openAssumptions` is listed there and never
produced. `unrecordableTheorem` is admission's refusal of a theorem that `recordTheorem` would
refuse. -/
inductive Violation where
  | invalidBoundary
  | modePrecondition
  | groundNotLive
  | unknownAssumption
  | shadowedAssumption
  | typeMismatch
  | disjointMeet
  | unknownMeet
  | unwitnessedCover
  | eigenNotFresh
  | eigenEscape
  | inadmissibleTerm
  | nonNativeRelation
  | stratification
  | exFalsoDisallowed
  | modeOnlyRule
  | openAssumptions
  | unrecordableTheorem
  deriving DecidableEq, Repr

/-- A derivation: the 21 kinds of `ProofNode`, and the chain of cells of a cover rule. Handles,
eigenvariables, boundaries and assumption identifiers are values of `N`. A quantifier rule's
template is the body of the quantified item, its variable `bvar 0`; a domain constraint and the
assumption or derivation for it are optional apart, as the kernel's fields are, so that an unpaired
one is refused as the kernel refuses it. -/
inductive Proof (N : Type) where
  | liveGround (b : N) (p : Pol) (a : Item N) (baseId : Option N)
  | assume (id b : N)
  | weaken (d : Proof N) (to : N)
  | impI (b id : N) (ante : Item N) (body : Proof N)
  | impE (premise cond : Proof N)
  | andI (l r : Proof N)
  | andE (pair : Proof N) (side : Side)
  | orI (wit : Proof N) (side : Side) (other : Item N)
  | orCover (b : N) (l r : Item N) (cells : Proof N)
  | orE (disj : Proof N) (lid : N) (lb : Proof N) (rid : N) (rb : Proof N)
  | glue (b : N) (a : Item N) (cells : Proof N)
  | allI (b dom eig : N) (body : Item N) (δ : Option (Item N)) (cid : Option N) (d : Proof N)
  | allE (u : Proof N) (t : N)
  | allEC (u : Proof N) (t : N) (c : Proof N)
  | exI (t dom : N) (body : Item N) (δ : Option (Item N)) (wit : Proof N)
  | exIC (t dom : N) (body : Item N) (δ : Option (Item N)) (wit c : Proof N)
  | exE (e : Proof N) (γ id : N) (cid : Option N) (body : Proof N)
  | flipI (d : Proof N)
  | flipE (d : Proof N)
  | eqRefl (b t : N)
  | eqSubst (eq tgt : Proof N) (dir : Dir) (pos : Option Nat)
  | reflI (b : N) (r : Item N)
  | efq (d : Proof N) (target : Item N)
  | cnil
  | ccons (cell : N) (d rest : Proof N)
  deriving Repr

/-- The overlap of two boundaries, as `meetStatus` reports it; an overlap whose meet is `⊥_B` is
`disjoint`. -/
inductive MeetS (N : Type) where
  | overlap (m : N)
  | disjoint
  | unknown
  deriving DecidableEq, Repr

/-- What `refl-intro` reads of a reflection: the kernel's refusal before evaluation (the stage out
of range or a level, `stratification`; the target not well scoped at its stage, `invalidBoundary`),
`Undetermined`, or whether the reflected judgment holds at its stage. -/
inductive ReflVal where
  | refused (v : Violation)
  | undetermined
  | value (holds : Bool)
  deriving DecidableEq, Repr

/-- Everything the checker reads from `Σ` and the boundary system. -/
structure Env (N : Type) where
  /-- `isDefinedNonEmptyBoundary`: a boundary of `𝔅(Σ)`, not `⊥_B`. -/
  declared : N → Bool
  refines : N → N → Bool
  meet : N → N → MeetS N
  /-- `isWitnessedCover` of a target and its list of cells. -/
  witnessed : N → List N → Bool
  /-- `isAdmissibleHandle` of a domain and a handle. -/
  admissible : N → N → Bool
  /-- `hasNativeRelation` of a boundary and a relation. -/
  native : N → N → Bool
  /-- A handle of some declared boundary, that is of `Dom(⊤_B)`. -/
  handle : N → Bool
  /-- `mentionedHandles`. -/
  stateHandle : N → Bool
  /-- The `Live` grounds of the snapshot: `none` when there is none, else the base identifiers of
  the `Live` entries that are base observations. -/
  live : N → Pol → Item N → Option (List N)
  refl : Item N → ReflVal
  monotone : Bool
  /-- `No-Gluts` for the snapshot taken with the cited items. -/
  collisionFree : Bool

/-- A ground a derivation requires. -/
structure Ground (N : Type) where
  b : N
  p : Pol
  item : Item N
  deriving DecidableEq, Repr

/-- An accepted derivation's judgment `(b, p, item)`, with its base identifiers and grounds. -/
structure Concl (N : Type) where
  b : N
  p : Pol
  item : Item N
  ids : List N
  grounds : List (Ground N)
  deriving DecidableEq, Repr

/-- Active assumptions: identifier, boundary, item. -/
abbrev Ctx (N : Type) := List (N × (N × Item N))

/-- Eigenvariables and witness variables in scope, with their domains. -/
abbrev Scope (N : Type) := List (N × N)

variable {N : Type}

/-- `∧E` picks a side. -/
def Side.pick {α : Type} : Side → α → α → α
  | .left, a, _ => a
  | .right, _, c => c

/-- `∨I` puts its witness on a side. -/
def Side.put : Side → Item N → Item N → Item N
  | .left, w, o => .or w o
  | .right, w, o => .or o w

/-- `equiv-subst` reads `t ≈ u` from `t` to `u` (`ltr`) or back. -/
def Dir.pick {α : Type} : Dir → α → α → α
  | .ltr, a, _ => a
  | .rtl, _, c => c

/-- The positions of a role list that hold `t`, counted from `i`. -/
def occ [DecidableEq N] (t : Term N) : List (N × Term N) → Nat → List Nat
  | [], _ => []
  | x :: xs, i => (if x.2 = t then [i] else []) ++ occ t xs (i + 1)

/-- The role list with position `i` holding `t`. -/
def setRole (t : Term N) : List (N × Term N) → Nat → List (N × Term N)
  | [], _ => []
  | x :: xs, 0 => (x.1, t) :: xs
  | x :: xs, i + 1 => x :: setRole t xs i

/-! ## Derivations -/

/-- Every node of a derivation, itself first (`proofNodes`). -/
def Proof.nodes : Proof N → List (Proof N)
  | n@(.liveGround ..) | n@(.assume ..) | n@(.eqRefl ..) | n@(.reflI ..) | n@.cnil => [n]
  | n@(.weaken d _) | n@(.andE d _) | n@(.orI d _ _) | n@(.flipI d) | n@(.flipE d)
  | n@(.impI _ _ _ d) | n@(.orCover _ _ _ d) | n@(.glue _ _ d) | n@(.allI _ _ _ _ _ _ d)
  | n@(.allE d _) | n@(.exI _ _ _ _ d) | n@(.efq d _) => n :: d.nodes
  | n@(.impE d e) | n@(.andI d e) | n@(.allEC d _ e) | n@(.exIC _ _ _ _ d e)
  | n@(.exE d _ _ _ e) | n@(.eqSubst d e _ _) | n@(.ccons _ d e) => n :: (d.nodes ++ e.nodes)
  | n@(.orE d _ e _ f) => n :: (d.nodes ++ e.nodes ++ f.nodes)

/-- The items a node takes as given (`introducedItems`). -/
def Proof.introducedHere : Proof N → List (Item N)
  | .liveGround _ _ a _ => [a]
  | .impI _ _ a _ => [a]
  | .orI _ _ o => [o]
  | .orCover _ l r _ => [l, r]
  | .allI _ _ _ _ δ _ _ => δ.toList
  | .efq _ t => [t]
  | _ => []

/-- The items a derivation takes as given. -/
def Proof.introduced (n : Proof N) : List (Item N) := n.nodes.flatMap Proof.introducedHere

/-- The node is `ex-falso-bottom`. -/
def Proof.isEfq : Proof N → Bool
  | .efq .. => true
  | _ => false

/-- The derivation uses `ex-falso-bottom`. -/
def Proof.usesExFalso (n : Proof N) : Bool := n.nodes.any Proof.isEfq

/-- The cells of a chain. -/
def Proof.cells : Proof N → List N
  | .ccons c _ rest => c :: rest.cells
  | _ => []

/-- The cover a node uses. -/
def Proof.coverHere : Proof N → List (N × List N)
  | .orCover b _ _ cs => [(b, cs.cells)]
  | .glue b _ cs => [(b, cs.cells)]
  | _ => []

/-- The covers a derivation uses (`coversUsed`), as a list; the comparison reads it as a set. -/
def Proof.covers (n : Proof N) : List (N × List N) := n.nodes.flatMap Proof.coverHere

/-! ## The checker -/

/-- A refusal unless `c` holds. -/
def req (c : Prop) [Decidable c] (v : Violation) : Except Violation Unit :=
  if c then .ok () else .error v

/-- The meet a binary rule concludes on (`meetStatus`). -/
def meetOf (env : Env N) (b₁ b₂ : N) : Except Violation N :=
  match env.meet b₁ b₂ with
  | .overlap m => .ok m
  | .disjoint => .error .disjointMeet
  | .unknown => .error .unknownMeet

/-- `isAdmissibleTerm`: a variable in scope whose domain refines `dom`, or an admissible handle. -/
def admissibleTerm [DecidableEq N] (env : Env N) (E : Scope N) (t dom : N) : Bool :=
  match E.lookup t with
  | some d => env.refines d dom
  | none => env.admissible dom t

/-- A reflection in `a` names a variable in scope. -/
def scopedRefl [DecidableEq N] (E : Scope N) (a : Item N) : Bool :=
  a.reflFvars.any fun h => (E.lookup h).isSome

/-- The freshness test of `∀I` and `∃E`: no variable in scope, no handle of `Σ`, no handle of an
active assumption, no handle of the quantified item. -/
def fresh [DecidableEq N] (env : Env N) (Γ : Ctx N) (E : Scope N) (x : N) (q : Item N) : Bool :=
  (E.lookup x).isNone && !env.stateHandle x && !(Γ.any fun g => decide (x ∈ g.2.2.fvars)) &&
    !decide (x ∈ q.fvars)

/-- A term `equiv-subst` may rewrite to: a variable in scope or a handle of a declared boundary. -/
def rewriteTarget [DecidableEq N] (env : Env N) (E : Scope N) : Term N → Bool
  | .fvar h => (E.lookup h).isSome || env.handle h
  | .bvar _ => false

/-- What each cell of a cover rule must derive: `or-cover-intro` a positive side of its
disjunction on the cell, `cover-glue` its item on the cell, with one polarity for all cells. -/
inductive CellSpec (N : Type) where
  | or (l r : Item N)
  | glue (a : Item N)

/-- A cell's result is good for the rule, `ag` being the polarity of the cells before it. -/
def CellSpec.good [DecidableEq N] [Ord N] : CellSpec N → N → Concl N → Option Pol → Bool
  | .or l r, c, x, _ =>
    decide (x.p = .pos ∧ x.b = c ∧ (x.item.canon = l.canon ∨ x.item.canon = r.canon))
  | .glue a, c, x, ag => decide (x.b = c ∧ x.item.canon = a.canon ∧ (ag = none ∨ ag = some x.p))

/-- The assumptions under `∀I`: the constraint's, when it has one. -/
def ctxAllI (Γ : Ctx N) (b eig : N) : Option (Item N) → Option N → Ctx N
  | some δ, some i => (i, (b, δ.open eig)) :: Γ
  | _, _ => Γ

/-- The assumptions under `∃E`: the body's, and the constraint's when the rule names one. -/
def ctxExE (Γ : Ctx N) (b γ id : N) (body : Item N) : Option (Item N) → Option N → Ctx N
  | some δ, some i => (i, (b, δ.open γ)) :: (id, (b, body.open γ)) :: Γ
  | _, _ => (id, (b, body.open γ)) :: Γ

variable [DecidableEq N] [Ord N]

mutual

/-- `verifyNode`: the judgment a derivation concludes under the assumptions `Γ` and the
variables `E` in scope, or the kernel's refusal. -/
def check (env : Env N) (m : Mode) (Γ : Ctx N) (E : Scope N) : Proof N → Except Violation (Concl N)
  | .liveGround b p a bid => do
    req (env.declared b) .invalidBoundary
    req (scopedRefl E a = false) .inadmissibleTerm
    match env.live b p a with
    | none => .error .groundNotLive
    | some bases =>
      match bid with
      | none => .ok ⟨b, p, a, [], [⟨b, p, a⟩]⟩
      | some i => do
        req (i ∈ bases) .groundNotLive
        .ok ⟨b, p, a, [i], [⟨b, p, a⟩]⟩
  | .assume id b => do
    req (env.declared b) .invalidBoundary
    match Γ.lookup id with
    | none => .error .unknownAssumption
    | some (b', a) => do
      req (env.refines b b') .invalidBoundary
      .ok ⟨b, .pos, a, [], []⟩
  | .weaken d to => do
    req (env.declared to) .invalidBoundary
    let r ← check env m Γ E d
    req (env.refines to r.b) .invalidBoundary
    .ok ⟨to, r.p, r.item, r.ids, r.grounds⟩
  | .impI b id ante body => do
    req (env.declared b) .invalidBoundary
    req (Γ.lookup id = none) .shadowedAssumption
    let r ← check env m ((id, (b, ante)) :: Γ) E body
    req (r.p = .pos ∧ r.b = b) .typeMismatch
    .ok ⟨b, .pos, .imp ante r.item, r.ids, r.grounds⟩
  | .impE dp dc => do
    let rp ← check env m Γ E dp
    let rc ← check env m Γ E dc
    req (rp.p = .pos ∧ rc.p = .pos) .typeMismatch
    match rc.item.asImp with
    | none => .error .typeMismatch
    | some (a, c) => do
      req (rp.item.canon = a.canon) .typeMismatch
      let mb ← meetOf env rp.b rc.b
      .ok ⟨mb, .pos, c, rp.ids ++ rc.ids, rp.grounds ++ rc.grounds⟩
  | .andI dl dr => do
    let rl ← check env m Γ E dl
    let rr ← check env m Γ E dr
    req (rl.p = .pos ∧ rr.p = .pos) .typeMismatch
    let mb ← meetOf env rl.b rr.b
    .ok ⟨mb, .pos, .and rl.item rr.item, rl.ids ++ rr.ids, rl.grounds ++ rr.grounds⟩
  | .andE d side => do
    let r ← check env m Γ E d
    req (r.p = .pos) .typeMismatch
    match r.item.asAnd with
    | none => .error .typeMismatch
    | some (a, c) => .ok ⟨r.b, .pos, side.pick a c, r.ids, r.grounds⟩
  | .orI d side other => do
    let r ← check env m Γ E d
    req (r.p = .pos) .typeMismatch
    .ok ⟨r.b, .pos, side.put r.item other, r.ids, r.grounds⟩
  | .orCover b l r cells => do
    req (env.declared b) .invalidBoundary
    req (cells.cells.all env.declared) .invalidBoundary
    req (cells.cells ≠ [] ∧ env.witnessed b cells.cells) .unwitnessedCover
    let (ids, gs, _) ← checkCells env m Γ E (.or l r) none cells
    .ok ⟨b, .pos, .or l r, ids, gs⟩
  | .orE dd lid lb rid rb => do
    let rd ← check env m Γ E dd
    req (rd.p = .pos) .typeMismatch
    match rd.item.asOr with
    | none => .error .typeMismatch
    | some (a, c) => do
      req (Γ.lookup lid = none ∧ Γ.lookup rid = none) .shadowedAssumption
      let rl ← check env m ((lid, (rd.b, a)) :: Γ) E lb
      let rr ← check env m ((rid, (rd.b, c)) :: Γ) E rb
      req (rl.p = .pos ∧ rr.p = .pos ∧ rl.b = rd.b ∧ rr.b = rd.b ∧ rl.item.canon = rr.item.canon)
        .typeMismatch
      .ok ⟨rd.b, .pos, rl.item, rd.ids ++ rl.ids ++ rr.ids, rd.grounds ++ rl.grounds ++ rr.grounds⟩
  | .glue b a cells => do
    req (env.declared b) .invalidBoundary
    req (cells.cells.all env.declared) .invalidBoundary
    req (cells.cells ≠ [] ∧ env.witnessed b cells.cells) .unwitnessedCover
    let (ids, gs, ag) ← checkCells env m Γ E (.glue a) none cells
    match ag with
    | none => .error .unwitnessedCover
    | some p => .ok ⟨b, p, a, ids, gs⟩
  | .allI b dom eig body δ cid d => do
    req (env.declared b ∧ env.declared dom) .invalidBoundary
    req (δ.isSome = cid.isSome) .typeMismatch
    req (∀ i ∈ cid, Γ.lookup i = none) .shadowedAssumption
    req (fresh env Γ E eig (mkQ .all dom body δ)) .eigenNotFresh
    let r ← check env m (ctxAllI Γ b eig δ cid) ((eig, dom) :: E) d
    req (r.p = .pos ∧ r.b = b ∧ r.item.canon = (body.open eig).canon) .typeMismatch
    .ok ⟨b, .pos, mkQ .all dom body δ, r.ids, r.grounds⟩
  | .allE du t => do
    let ru ← check env m Γ E du
    req (ru.p = .pos) .typeMismatch
    match ru.item.asQ .all with
    | none => .error .typeMismatch
    | some (dom, body, δ) => do
      req (admissibleTerm env E t dom) .inadmissibleTerm
      match δ with
      | some _ => .error .typeMismatch
      | none => .ok ⟨ru.b, .pos, body.open t, ru.ids, ru.grounds⟩
  | .allEC du t dc => do
    let ru ← check env m Γ E du
    req (ru.p = .pos) .typeMismatch
    match ru.item.asQ .all with
    | none => .error .typeMismatch
    | some (dom, body, δ) => do
      req (admissibleTerm env E t dom) .inadmissibleTerm
      match δ with
      | none => .error .typeMismatch
      | some δ => do
        let rc ← check env m Γ E dc
        req (rc.p = .pos ∧ rc.b = ru.b ∧ rc.item.canon = (δ.open t).canon) .typeMismatch
        .ok ⟨ru.b, .pos, body.open t, ru.ids ++ rc.ids, ru.grounds ++ rc.grounds⟩
  | .exI t dom body δ dw => do
    req (env.declared dom) .invalidBoundary
    req (δ = none) .typeMismatch
    req (admissibleTerm env E t dom) .inadmissibleTerm
    let rw ← check env m Γ E dw
    req (rw.p = .pos ∧ rw.item.canon = (body.open t).canon) .typeMismatch
    .ok ⟨rw.b, .pos, .quant .ex dom body, rw.ids, rw.grounds⟩
  | .exIC t dom body δ dw dc => do
    req (env.declared dom) .invalidBoundary
    match δ with
    | none => .error .typeMismatch
    | some δ => do
      req (admissibleTerm env E t dom) .inadmissibleTerm
      let rw ← check env m Γ E dw
      req (rw.p = .pos ∧ rw.item.canon = (body.open t).canon) .typeMismatch
      let rc ← check env m Γ E dc
      req (rc.p = .pos ∧ rc.b = rw.b ∧ rc.item.canon = (δ.open t).canon) .typeMismatch
      .ok ⟨rw.b, .pos, .quantC .ex dom body δ, rw.ids ++ rc.ids, rw.grounds ++ rc.grounds⟩
  | .exE de γ id cid db => do
    let re ← check env m Γ E de
    req (re.p = .pos) .typeMismatch
    match re.item.asQ .ex with
    | none => .error .typeMismatch
    | some (dom, body, δ) => do
      req (fresh env Γ E γ re.item) .eigenNotFresh
      req (Γ.lookup id = none) .shadowedAssumption
      req (∀ i ∈ cid, δ.isSome) .typeMismatch
      req (∀ i ∈ cid, Γ.lookup i = none ∧ i ≠ id) .shadowedAssumption
      let rb ← check env m (ctxExE Γ re.b γ id body δ cid) ((γ, dom) :: E) db
      req (rb.p = .pos ∧ rb.b = re.b) .typeMismatch
      req (γ ∉ rb.item.fvars) .eigenEscape
      req (∀ g ∈ rb.grounds, γ ∉ g.item.fvars) .eigenEscape
      .ok ⟨re.b, .pos, rb.item, re.ids ++ rb.ids, re.grounds ++ rb.grounds⟩
  | .flipI d => do
    let r ← check env m Γ E d
    .ok ⟨r.b, r.p.opp, .flip r.item, r.ids, r.grounds⟩
  | .flipE d => do
    let r ← check env m Γ E d
    match r.item.asFlip with
    | none => .error .typeMismatch
    | some a => .ok ⟨r.b, r.p.opp, a, r.ids, r.grounds⟩
  | .eqRefl b t => do
    req (env.declared b) .invalidBoundary
    req (admissibleTerm env E t b) .inadmissibleTerm
    .ok ⟨b, .pos, .equiv b (.fvar t) (.fvar t), [], []⟩
  | .eqSubst de dt dir pos => do
    let re ← check env m Γ E de
    let rt ← check env m Γ E dt
    req (re.p = .pos) .typeMismatch
    match re.item.asEquiv, rt.item.asAtom with
    | some (d, l, r), some (rel, roles) => do
      let mb ← meetOf env re.b rt.b
      req (env.refines re.b d ∧ env.native d rel) .nonNativeRelation
      req (rewriteTarget env E (dir.pick r l)) .typeMismatch
      let os := occ (dir.pick l r) roles 0
      let at? := match pos with
        | some i => some i
        | none => match os with | [i] => some i | _ => none
      match at? with
      | none => .error .typeMismatch
      | some i => do
        req (∃ j ∈ os, j = i) .typeMismatch
        .ok ⟨mb, rt.p, .atom rel (setRole (dir.pick r l) roles i), re.ids ++ rt.ids, re.grounds ++ rt.grounds⟩
    | _, _ => .error .typeMismatch
  | .reflI b r => do
    req (env.declared b) .invalidBoundary
    req (r.isStagedRefl) .typeMismatch
    match env.refl r with
    | .refused v => .error v
    | .undetermined => do
      req (scopedRefl E r = false) .inadmissibleTerm
      .error .groundNotLive
    | .value h => do
      req (scopedRefl E r = false) .inadmissibleTerm
      .ok ⟨b, if h then .pos else .neg, r, [], []⟩
  | .efq d target => do
    req (m = .int) .exFalsoDisallowed
    let r ← check env m Γ E d
    req (r.p = .pos ∧ r.item = .bot) .typeMismatch
    .ok ⟨r.b, .pos, target, r.ids, r.grounds⟩
  | .cnil => .error .typeMismatch
  | .ccons .. => .error .typeMismatch
termination_by structural n => n

/-- The cells of a cover rule, in order: each cell's derivation checked and its result tested by
`spec` before the next cell (the kernel's loop). Returns the merged base identifiers and grounds,
and the cells' common polarity. -/
def checkCells (env : Env N) (m : Mode) (Γ : Ctx N) (E : Scope N) (spec : CellSpec N)
    (ag : Option Pol) : Proof N → Except Violation (List N × List (Ground N) × Option Pol)
  | .cnil => .ok ([], [], ag)
  | .ccons c d rest => do
    let x ← check env m Γ E d
    req (spec.good c x ag) .typeMismatch
    let (ids, gs, ag') ← checkCells env m Γ E spec (some x.p) rest
    .ok (x.ids ++ ids, x.grounds ++ gs, ag')
  | _ => .error .typeMismatch
termination_by structural n => n

end

/-- `verifyDerivation`: the undeclared-boundary precheck, the mode precondition, then `check` from
no assumptions. Its covers are `Proof.covers`. -/
def verify (env : Env N) (m : Mode) (n : Proof N) : Except Violation (Concl N) := do
  req (∀ a ∈ n.introduced, ∀ d ∈ a.boundaries, env.declared d) .invalidBoundary
  req (m = .core ∨ (env.monotone ∧ env.collisionFree)) .modePrecondition
  check env m [] [] n

/-- `admitVerifiedDerivation`, up to recording: a verified derivation is admitted unless it uses
`ex-falso-bottom`, names a handle outside every domain, or concludes what `recordTheorem` refuses,
which for a verified derivation is a positive `⊥` (`unrecordableTheorem`). The kernel refuses a
theorem identifier already used in the inquiry the same way; the model takes no identifier. -/
def admitDerivation (env : Env N) (m : Mode) (n : Proof N) : Except Violation (Concl N) := do
  let c ← verify env m n
  req (n.usesExFalso = false) .modeOnlyRule
  req (∀ a ∈ c.item :: c.grounds.map Ground.item, ∀ h ∈ a.fvars, env.handle h) .inadmissibleTerm
  req (¬ (c.p = .pos ∧ c.item = .bot)) .unrecordableTheorem
  .ok c

end ULFormal.ND
