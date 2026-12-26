import ULFormal.Finite

/-!
# Items of `UL-Core`, locally nameless

The items of `spec/core.md` §1 (G3) as `Π(Σ)` of §5 item 14 reads them. Names of relations, roles,
handles, boundaries and reflection statuses are values of one type `N` with decidable equality and
an order, so that the same definitions run with strings in the `wfs` executable and with small
types in proofs.

Binders are locally nameless ([[lean-binder-encoding]]): a handle position holds either a
handle (`Term.fvar`) or a variable bound by an enclosing quantifier, written as its de Bruijn index
(`Term.bvar`, 0 for the innermost). A quantifier keeps no name for its variable, so two items that
differ only in the names of their bound variables are the same item, as the maintainer decided on
2026-11-29: `∀(x : D) P(x)` and `∀(y : D) P(y)` are both `quant .all D (atom P [(r, bvar 0)])`.
The instance `A(w)` of a quantifier body is `Item.open`, which puts the handle `w` where the
quantifier's own variable stands; no substitution can capture, so no renaming is needed.

A relational atom names its handles by role, so the order in which its roles are listed carries no
meaning. `Item.canon` lists every atom's roles in a fixed order, and the definitions of `Π(Σ)` apply
it to every item they build, so that equal atoms are equal values.

A quantifier with a domain constraint `[δ]` is `quantC`, one without is `quant`: two constructors
instead of an optional field keep the type free of nested occurrences, so that Lean derives its
decidable equality.
-/

namespace ULFormal.Pi

/-- The polarity of a record: `+` (`pos`) or `-` (`neg`). -/
inductive Pol where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- The opposite polarity `p̄`. -/
def Pol.opp : Pol → Pol
  | .pos => .neg
  | .neg => .pos

/-- A handle position: a handle, or the variable bound by the enclosing quantifier `i` levels out
(0 for the innermost). -/
inductive Term (N : Type) where
  | fvar (h : N)
  | bvar (i : Nat)
  deriving DecidableEq, Repr

/-- The universal or the existential quantifier. -/
inductive QKind where
  | all
  | ex
  deriving DecidableEq, Repr

/-- What a reflection item asserts of the judgment it reflects: a polarity, or a status. -/
inductive Judgment (N : Type) where
  | pol (p : Pol)
  | status (s : N)
  deriving DecidableEq, Repr

/-- An item of G3. `refl` and `ref` take part in `Π(Σ)` only as whole items (reading-direct-sub-items and reading-no-theorem-reflection-values); the target
of a reflection is kept so that a quantifier instance reaches the handles inside it. -/
inductive Item (N : Type) where
  /-- A relational atom `R(r₁: t₁, …)`, nullary when it has no roles. -/
  | atom (rel : N) (roles : List (N × Term N))
  /-- `⊥`. -/
  | bot
  /-- `t ≈_D u`. -/
  | equiv (d : N) (l r : Term N)
  /-- The polarity flip `~A`. -/
  | flip (a : Item N)
  | and (a c : Item N)
  | or (a c : Item N)
  /-- The conditional `A → C`. -/
  | imp (a c : Item N)
  /-- `∀(x : D) A(x)` or `∃(x : D) A(x)`, the body under one binder. -/
  | quant (k : QKind) (d : N) (body : Item N)
  /-- `∀(x : D ⊓ [δ]) A(x)` or `∃(x : D ⊓ [δ]) A(x)`, body and constraint under one binder. -/
  | quantC (k : QKind) (d : N) (body δ : Item N)
  /-- A reflection `Refl_k(J)`, optionally at a stage, of a judgment on boundary `b`. -/
  | refl (level : Nat) (stage : Option Nat) (b : N) (j : Judgment N) (target : Item N)
  /-- A named reference `@name`. -/
  | ref (name : N)
  deriving DecidableEq, Repr

variable {N : Type}

/-- Puts the handle `h` where the variable bound `k` levels out stands. -/
def Term.openAt (k : Nat) (h : N) : Term N → Term N
  | .bvar i => if i = k then .fvar h else .bvar i
  | .fvar g => .fvar g

/-- Puts the handle `h` where the variable bound `k` levels out stands, throughout an item. -/
def Item.openAt (k : Nat) (h : N) : Item N → Item N
  | .atom rel roles => .atom rel (roles.map fun x => (x.1, x.2.openAt k h))
  | .bot => .bot
  | .equiv d l r => .equiv d (l.openAt k h) (r.openAt k h)
  | .flip a => .flip (a.openAt k h)
  | .and a c => .and (a.openAt k h) (c.openAt k h)
  | .or a c => .or (a.openAt k h) (c.openAt k h)
  | .imp a c => .imp (a.openAt k h) (c.openAt k h)
  | .quant q d body => .quant q d (body.openAt (k + 1) h)
  | .quantC q d body δ => .quantC q d (body.openAt (k + 1) h) (δ.openAt (k + 1) h)
  | .refl lv st b j t => .refl lv st b j (t.openAt k h)
  | .ref n => .ref n

/-- The instance `A(h)` of a quantifier body `A`: the handle `h` in place of the quantifier's
variable. -/
def Item.open (body : Item N) (h : N) : Item N := body.openAt 0 h

/-- No variable of the term is bound outside the `k` binders around it. -/
def Term.lcAt (k : Nat) : Term N → Bool
  | .bvar i => decide (i < k)
  | .fvar _ => true

/-- No variable of the item is bound outside the `k` binders around it; `lcAt 0` says the item is
closed, as every item of `Σ`, of `Q` and of `U(Σ, Q)` is. -/
def Item.lcAt (k : Nat) : Item N → Bool
  | .atom _ roles => roles.all fun x => x.2.lcAt k
  | .bot => true
  | .equiv _ l r => l.lcAt k && r.lcAt k
  | .flip a => a.lcAt k
  | .and a c => a.lcAt k && c.lcAt k
  | .or a c => a.lcAt k && c.lcAt k
  | .imp a c => a.lcAt k && c.lcAt k
  | .quant _ _ body => body.lcAt (k + 1)
  | .quantC _ _ body δ => body.lcAt (k + 1) && δ.lcAt (k + 1)
  | .refl _ _ _ _ t => t.lcAt k
  | .ref _ => true

/-- The number of constructors and roles of an item. -/
def Item.size : Item N → Nat
  | .atom _ roles => 1 + roles.length
  | .bot => 1
  | .equiv _ _ _ => 3
  | .flip a => 1 + a.size
  | .and a c => 1 + a.size + c.size
  | .or a c => 1 + a.size + c.size
  | .imp a c => 1 + a.size + c.size
  | .quant _ _ body => 1 + body.size
  | .quantC _ _ body δ => 1 + body.size + δ.size
  | .refl _ _ _ _ t => 1 + t.size
  | .ref _ => 1

/-! ## Literals -/

/-- What a literal of M1(i) is about (core.md §2 CORE-22): a relation, the congruence `≈_D` of a
boundary, `⊥`, a relation or `⊥` quoted by a reflection item, or a named reference. A quoted
relation is not the relation. -/
inductive LitAtom (N : Type) where
  | rel (r : N)
  | eqv (d : N)
  | bot
  | qrel (r : N)
  | qbot
  | ref (n : N)
  deriving DecidableEq, Repr

/-- A signed literal of M1(i). It names no handle. -/
abbrev Lit (N : Type) := Pol × LitAtom N

section Canon

variable [Ord N]

/-- The order of handle positions within a role: variables first, by index, then handles. -/
def Term.le : Term N → Term N → Bool
  | .bvar i, .bvar j => decide (i ≤ j)
  | .bvar _, .fvar _ => true
  | .fvar _, .bvar _ => false
  | .fvar a, .fvar b => compare a b != .gt

/-- The order in which `Item.canon` lists an atom's roles: by role name, then by position. -/
def roleLe (x y : N × Term N) : Bool :=
  match compare x.1 y.1 with
  | .lt => true
  | .gt => false
  | .eq => x.2.le y.2

/-- Inserts a role into a list sorted by `roleLe`. -/
def insertRole (x : N × Term N) : List (N × Term N) → List (N × Term N)
  | [] => [x]
  | y :: ys => bif roleLe x y then x :: y :: ys else y :: insertRole x ys

/-- Sorts an atom's roles by `roleLe`. -/
def sortRoles : List (N × Term N) → List (N × Term N)
  | [] => []
  | x :: xs => insertRole x (sortRoles xs)

/-- The item with every atom's roles listed in `roleLe` order. -/
def Item.canon : Item N → Item N
  | .atom rel roles => .atom rel (sortRoles roles)
  | .bot => .bot
  | .equiv d l r => .equiv d l r
  | .flip a => .flip a.canon
  | .and a c => .and a.canon c.canon
  | .or a c => .or a.canon c.canon
  | .imp a c => .imp a.canon c.canon
  | .quant q d body => .quant q d body.canon
  | .quantC q d body δ => .quantC q d body.canon δ.canon
  | .refl lv st b j t => .refl lv st b j t.canon
  | .ref n => .ref n

end Canon

section Rewrites

variable [DecidableEq N]

/-- Every role list obtained by putting a handle of `H` at one position (item 14, Universe: the
congruence rewrites of a relational atom, reading-universe-congruence-rewrites). -/
def positionRewrites (H : List N) : List (N × Term N) → List (List (N × Term N))
  | [] => []
  | x :: rest =>
    H.map (fun u => (x.1, .fvar u) :: rest) ++ (positionRewrites H rest).map (x :: ·)

/-- Every role list obtained by replacing one occurrence of `t` with `u` (item 14, Congruence:
"`R'` replaces one occurrence of `t` in `R` by `u`", reading-congruence-rule-rewrite). -/
def oneReplacements (t u : Term N) : List (N × Term N) → List (List (N × Term N))
  | [] => []
  | x :: rest =>
    (if x.2 = t then [(x.1, u) :: rest] else []) ++ (oneReplacements t u rest).map (x :: ·)

end Rewrites

end ULFormal.Pi
