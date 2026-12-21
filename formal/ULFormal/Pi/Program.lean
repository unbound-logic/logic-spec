import ULFormal.Program
import ULFormal.Pi.Universe

/-!
# The evaluation program `Π(Σ)`

`pi σ Q` is the ground normal program of `spec/core.md` §5 item 14 for the inquiry state `σ` and
the queried items `Q`, over the atoms `rec(B, p, A)`, `live(B, p, A)`, `coll(B, A)` and `obs(B, A)`
for `B ∈ 𝔅(Σ)` and `A ∈ U(Σ, Q)`:

```text
coll(B, A) ← rec(B, +, A), rec(B, -, A)
obs(B, A)  ← coll(B', A)                          for every B' ∈ 𝔅(Σ) with B' ⊑ B

for every instance of a rule with conclusion (B, p, A), record premises R and Live premises L:
  rec(B, p, A)  ← rec(P) for each P ∈ R, live(P) for each P ∈ L
  live(B, p, A) ← live(P) for each P ∈ R ∪ L, not obs(B, A)
```

Each rule of item 14's table becomes a list of instances (`Inst`): a conclusion and a list of
requirements, each met by any one of its alternatives, an alternative being a conjunction of
premises. A requirement with several alternatives (`∨` by cover, `∀` generic and `∃` exclusion over
a constrained domain) stands for one instance per choice (reading-exists-exclusion-handles), which `choices` spells out: the
program has no atom besides the four kinds above. An instance whose conclusion lies outside
`𝔅(Σ) × U(Σ, Q)` does not exist, and an alternative with a premise outside it never holds (reading-atoms-only-for-universe);
`instRules` drops both, so every atom of `pi σ Q` lies in `𝔅(Σ) × U(Σ, Q)`. The instances follow
the clean-room oracle's reading of item 14 (`test/oracle/pi-sigma.ts`, `evaluatePi`), with the
choices of `test/oracle/AMBIGUITIES.md` cited where they apply. The oracle implements no theorem
value (reading-no-theorem-reflection-values); the Theorem row (`thmInsts`) follows the kernel (`src/engine.ts`, `evaluatePi`).

Queries are evaluated above `Σ` (item 14, Atoms; reading-queries-above-sigma): an instance whose conclusion lies in
`U(Σ, ∅)` takes every premise from `U(Σ, ∅)`, and one with a premise outside it does not exist.
`piOn₂ σ U₀ U` is `Π(Σ)` over `U` with the lower stratum `U₀` (`instRules₂`), and
`pi σ Q = piOn₂ σ (univ σ []) (univ σ Q)`; with `Q = []` the strata coincide and `pi σ []` is
`piOn σ (univ σ [])` (`piOn₂_self`). `ULFormal.Pi.Query` proves the conservativity this gives.

`pi` is total and leaves out the Scoped Cut instances over pairs whose meet is ambiguous, as item 14
(Role) does when it asks whether such an instance can fire. `evalPi` is the checked entry point: it
rejects a state that is not a valid `Σ` (reading-invalid-states-rejected), a universe `U(Σ, ∅)` or `U(Σ, Q)` that did not close
within its fuel, and a Scoped Cut instance over an ambiguous pair whose `Live` premises are both
true in `Γ(∅)`, the least model of the program read with every `obs` atom false (reading-ambiguous-meet-error and reading-cut-needs-ambiguous-meet), unless
the instance is one the stratification removes (`ambiguousCuts`); otherwise it returns `pi σ Q`.
-/

namespace ULFormal.Pi

open ULFormal

/-- An atom of `Π(Σ)`. -/
inductive PiAtom (N : Type) where
  /-- `rec(B, p, A)`: a ground record of polarity `p` for `A` on `B` (named `record`, since Lean
  reserves `rec` for the recursor). -/
  | record (b : N) (p : Pol) (a : Item N)
  /-- `live(B, p, A)`: that record is transmission-authorized. -/
  | live (b : N) (p : Pol) (a : Item N)
  | coll (b : N) (a : Item N)
  | obs (b : N) (a : Item N)
  deriving DecidableEq, Repr

/-- A premise of a rule instance: the record `(b, p, a)`, as a record premise or a `Live`
premise. -/
structure Prem (N : Type) where
  b : N
  p : Pol
  a : Item N
  live : Bool
  deriving Repr

/-- A rule instance with conclusion `(b, p, a)`: each requirement is met by any one of its
alternatives, and an alternative is a conjunction of premises. -/
structure Inst (N : Type) where
  b : N
  p : Pol
  a : Item N
  reqs : List (List (List (Prem N)))
  deriving Repr

variable {N : Type}

/-- The atom a premise contributes to the `rec` rule: `rec(P)` for a record premise, `live(P)` for
a `Live` premise. -/
def Prem.recAtom (pr : Prem N) : PiAtom N :=
  bif pr.live then .live pr.b pr.p pr.a else .record pr.b pr.p pr.a

/-- The atom a premise contributes to the `live` rule: `live(P)`. -/
def Prem.liveAtom (pr : Prem N) : PiAtom N := .live pr.b pr.p pr.a

/-- The premise lists of the instances a list of requirements stands for: one alternative of each
requirement, concatenated. A requirement with no alternative leaves no choice. -/
def choices {α : Type} : List (List (List α)) → List (List α)
  | [] => [[]]
  | alts :: rest => alts.flatMap fun alt => (choices rest).map fun ps => alt ++ ps

/-- The two polarities. -/
def pols : List Pol := [.pos, .neg]

/-- The `coll` rule of every slot. -/
def collRules (Bs : List N) (U : List (Item N)) : Program (PiAtom N) :=
  Bs.flatMap fun b => U.map fun a => ⟨.coll b a, [.record b .pos a, .record b .neg a], []⟩

section Decidable

variable [DecidableEq N]

/-- The premise is a record of `𝔅(Σ) × U(Σ, Q)`. -/
def Prem.inRange (Bs : List N) (U : List (Item N)) (pr : Prem N) : Bool :=
  memB pr.b Bs && memB pr.a U

/-- The `rec` rule of an instance for the premises `ps`. -/
def Inst.recRule (i : Inst N) (ps : List (Prem N)) : Rule (PiAtom N) :=
  ⟨.record i.b i.p i.a, ps.map Prem.recAtom, []⟩

/-- The `live` rule of an instance for the premises `ps`. -/
def Inst.liveRule (i : Inst N) (ps : List (Prem N)) : Rule (PiAtom N) :=
  ⟨.live i.b i.p i.a, ps.map Prem.liveAtom, [.obs i.b i.a]⟩

/-- The requirements of an instance with their alternatives reduced to those whose premises all lie
in `𝔅(Σ) × U(Σ, Q)` (reading-atoms-only-for-universe). -/
def Inst.usable (Bs : List N) (U : List (Item N)) (i : Inst N) : List (List (List (Prem N))) :=
  i.reqs.map fun alts => alts.filter fun alt => alt.all (Prem.inRange Bs U)

/-- The rules of an instance: none when its conclusion lies outside `𝔅(Σ) × U(Σ, Q)`; otherwise a
`rec` rule and a `live` rule for each choice of a usable alternative per requirement. -/
def instRules (Bs : List N) (U : List (Item N)) (i : Inst N) : Program (PiAtom N) :=
  bif memB i.b Bs && memB i.a U then
    (choices (i.usable Bs U)).flatMap fun ps => [i.recRule ps, i.liveRule ps]
  else []

/-- The `obs` rules: `obs(B, A) ← coll(B', A)` for every `B' ∈ 𝔅(Σ)` with `B' ⊑ B`. -/
def obsRules (A : BoundaryAlgebra N) (U : List (Item N)) : Program (PiAtom N) :=
  A.bounds.flatMap fun b => U.flatMap fun a => (A.subs b).map fun b' => ⟨.obs b a, [.coll b' a], []⟩

end Decidable

/-! ## The rule instances of item 14's table -/

section Instances

variable [DecidableEq N] [Ord N]

/-- A record premise. -/
def R (b : N) (p : Pol) (a : Item N) : Prem N := ⟨b, p, a, false⟩

/-- A `Live` premise. -/
def L (b : N) (p : Pol) (a : Item N) : Prem N := ⟨b, p, a, true⟩

/-- Requirements of one premise each. -/
def each (ps : List (Prem N)) : List (List (List (Prem N))) := ps.map fun pr => [[pr]]

/-- Base: `(B, p, A)` for `Observe±(B, A, w)` in `G±`. -/
def baseInsts (σ : State N) : List (Inst N) :=
  σ.observations.map fun o => ⟨o.b, o.p, o.item.canon, []⟩

/-- Structural: `(B, -, ⊥)` on every boundary; `(B, +, A → ⊥)` and `(B, -, A)` for a collapse
`B ⊓ [A] = ⊥_B`, on that `B` only (reading-collapse-on-its-boundary). Structural reflexivity is with the `≈` rules, and
reflection values are `reflInsts`. -/
def structuralInsts (σ : State N) : List (Inst N) :=
  σ.alg.bounds.map (fun b => ⟨b, .neg, .bot, []⟩) ++
    σ.collapses.flatMap fun c =>
      [⟨c.b, .pos, (Item.imp c.item .bot).canon, []⟩, ⟨c.b, .neg, c.item.canon, []⟩]

/-- Downward heredity: `(B', p, A)` from the record `(B, p, A)` for `B' ⊑ B`; `B' = B` adds
nothing. -/
def heredityInsts (A : BoundaryAlgebra N) (U : List (Item N)) : List (Inst N) :=
  A.bounds.flatMap fun b => (A.subs b).flatMap fun b' =>
    bif decide (b' = b) then []
    else U.flatMap fun a => pols.map fun p => ⟨b', p, a, each [R b p a]⟩

/-- The instances of `∨E` for `A ∨ C`: `(B, +, E)` for every `E` with `A → E` and `C → E` in
`U(Σ, Q)` (reading-or-elim-range). -/
def orElimInsts (Bs : List N) (U : List (Item N)) (x y : Item N) : List (Inst N) :=
  let es := U.filterMap fun i =>
    match i with
    | .imp x' e => bif decide (x' = x) && memB (Item.imp y e) U then some e else none
    | _ => none
  es.flatMap fun e =>
    Bs.map fun b => ⟨b, .pos, e, each [L b .pos (.or x y), L b .pos (.imp x e), L b .pos (.imp y e)]⟩

/-- Scoped Cut for `A → C`: `(B₁ ⊓ B₂, +, C)` from `Live (B₁, +, A)` and `Live (B₂, +, A → C)`
when `B₁` and `B₂` are known to overlap; a disjoint or unknown overlap licenses nothing (reading-overlap-from-meet-status and reading-scoped-cut-reads-overlap),
and an ambiguous one is set aside for `evalPi` (reading-ambiguous-meet-error and reading-cut-needs-ambiguous-meet). -/
def cutInsts (A : BoundaryAlgebra N) (x c : Item N) : List (Inst N) :=
  A.bounds.flatMap fun b1 => A.bounds.flatMap fun b2 =>
    match A.meet b1 b2 with
    | .overlap m => [⟨m, .pos, c, each [L b1 .pos x, L b2 .pos (.imp x c)]⟩]
    | _ => []

/-- `∀E`, `∀` counterexample and `∀` generic, or `∃I` and `∃` exclusion, on boundary `b` for the
quantifier `a` whose instances are `ws`, each an instance of the body with the instance of the
constraint if there is one. The enumerative rules need `CloseDomain(D)`, or for a `∀` a
`CloseSlot(D, u)` of that item, with `D ≠ ⊥_B` (reading-forall-generic-empty-domains and
reading-bottom-closure-ignored); over an empty `Dom(D)` they have no requirement. -/
def quantInsts (b : N) (a : Item N) (k : QKind) (closed : Bool)
    (ws : List (Item N × Option (Item N))) : List (Inst N) :=
  let plusDelta : Option (Item N) → List (Prem N) := fun
    | some dw => [L b .pos dw]
    | none => []
  match k with
  | .all =>
    ws.flatMap (fun w =>
        [⟨b, .pos, w.1, each (L b .pos a :: plusDelta w.2)⟩,
          ⟨b, .neg, a, each (R b .neg w.1 :: plusDelta w.2)⟩]) ++
      (bif closed then
        [⟨b, .pos, a, ws.map fun w =>
          match w.2 with
          | some dw => [[L b .neg dw], [L b .pos w.1, L b .pos dw]]
          | none => [[L b .pos w.1]]⟩]
      else [])
  | .ex =>
    ws.map (fun w => ⟨b, .pos, a, each (L b .pos w.1 :: plusDelta w.2)⟩) ++
      (bif closed then
        [⟨b, .neg, a, ws.map fun w =>
          match w.2 with
          | some dw => [[R b .neg w.1], [L b .neg dw]]
          | none => [[R b .neg w.1]]⟩]
      else [])

/-- Whether `σ` holds a slot closure `CloseSlot(D, u)` of the item `a` over `d`: `u` and `a` are
the same up to renaming of bound variables, as MT-10's CORE-20 theorems compare items. -/
def State.slotD (σ : State N) (d : N) (a : Item N) : Bool :=
  σ.slotClosed.any fun p => decide (p.1 = d) && decide (p.2.canon = a.canon)

/-- The gate of the enumerative rules for the quantifier `a` of kind `k` over `d`: `∀` generic
needs `CloseDomain(D)` or a `CloseSlot(D, u)` of `a`, the `∃` exclusion needs `CloseDomain(D)`, and
both need `D ≠ ⊥_B` (reading-forall-generic-empty-domains and reading-bottom-closure-ignored). -/
def quantGate (σ : State N) (k : QKind) (d : N) (a : Item N) : Bool :=
  match k with
  | .all => (memB d σ.closed || σ.slotD d a) && !decide (d = σ.alg.bot)
  | .ex => memB d σ.closed && !decide (d = σ.alg.bot)

/-- The rules keyed by the shape of an item `a` of `U(Σ, Q)`: polarity flip, `∧`, `∨`, `→` and the
quantifiers. -/
def shapeInsts (σ : State N) (U : List (Item N)) (a : Item N) : List (Inst N) :=
  let A := σ.alg
  let Bs := A.bounds
  match a with
  | .flip x =>
    Bs.flatMap fun b => pols.flatMap fun p =>
      [⟨b, p.opp, a, each [R b p x]⟩, ⟨b, p.opp, x, each [R b p a]⟩]
  | .and x y =>
    Bs.flatMap fun b =>
      [⟨b, .pos, a, each [L b .pos x, L b .pos y]⟩, ⟨b, .pos, x, each [L b .pos a]⟩,
        ⟨b, .pos, y, each [L b .pos a]⟩, ⟨b, .neg, a, each [R b .neg x]⟩,
        ⟨b, .neg, a, each [R b .neg y]⟩]
  | .or x y =>
    Bs.flatMap (fun b =>
        (A.minimalCovers b).map (fun cells =>
          ⟨b, .pos, a, cells.map fun c => [[L c .pos x], [L c .pos y]]⟩) ++
        [⟨b, .neg, a, each [R b .neg x, R b .neg y]⟩]) ++
      orElimInsts Bs U x y
  | .imp x c =>
    cutInsts A x c ++
      Bs.flatMap fun b =>
        ⟨b, .neg, a, each [R b .neg c, L b .pos x]⟩ ::
          (match c with
            | .bot => [⟨b, .neg, x, each [L b .pos a]⟩]
            | _ => [])
  | .quant k d body =>
    Bs.flatMap fun b =>
      quantInsts b a k (quantGate σ k d a) ((A.handles d).map fun h => ((body.open h).canon, none))
  | .quantC k d body δ =>
    Bs.flatMap fun b =>
      quantInsts b a k (quantGate σ k d a)
        ((A.handles d).map fun h => ((body.open h).canon, some (δ.open h).canon))
  | _ => []

/-- Incompatibility: `(B', -, C)` from `Live (B', +, A)` and `(B', -, A)` from `Live (B', +, C)`
for `A ⊥_B C` and every `B' ⊑ B` (reading-incompatibility-sub-boundaries). -/
def incompInsts (σ : State N) : List (Inst N) :=
  σ.incompatibilities.flatMap fun c => (σ.alg.subs c.b).flatMap fun b' =>
    [⟨b', .neg, c.right.canon, each [L b' .pos c.left.canon]⟩,
      ⟨b', .neg, c.left.canon, each [L b' .pos c.right.canon]⟩]

/-- Congruence for `t ≈_D u` with `t ≠ u`: `(B, p, R')` from `Live (B, +, t ≈_D u)` and
`Live (B, p, R)`, for every relational atom `R` of `U(Σ, Q)` of a relation native to `D` (reading-congruence-relational-atoms),
every `R'` that replaces one occurrence of `t` in `R` by `u` (reading-congruence-rule-rewrite), and every `B ⊑ D`. -/
def congruenceInsts (A : BoundaryAlgebra N) (U : List (Item N)) (d : N) (l r : Term N) :
    List (Inst N) :=
  U.flatMap fun i =>
    match i with
    | .atom rel roles =>
      bif A.native d rel then
        (oneReplacements l r roles).flatMap fun rs =>
          (A.subs d).flatMap fun b => pols.map fun p =>
            ⟨b, p, (Item.atom rel rs).canon, each [L b .pos (.equiv d l r), L b p i]⟩
      else []
    | _ => []

/-- The `≈` rules for an item `t ≈_D u` of `U(Σ, Q)`: structural reflexivity `(D, +, t ≈_D t)` for
`t ∈ Dom(D)` on `D` itself (reading-structural-reflexivity), symmetry, transitivity with every `u ≈_D v` of `U(Σ, Q)`, and
congruence. -/
def equivInsts (A : BoundaryAlgebra N) (U : List (Item N)) : Item N → List (Inst N)
  | .equiv d l r =>
    let a := Item.equiv d l r
    let refl : List (Inst N) :=
      match l with
      | .fvar h =>
        bif decide (l = r) && memB d A.bounds && memB h (A.handles d) then [⟨d, .pos, a, []⟩]
        else []
      | .bvar _ => []
    let trans := U.filterMap fun i =>
      match i with
      | .equiv d' l' v => bif decide (d' = d) && decide (l' = r) then some v else none
      | _ => none
    refl ++
      A.bounds.map (fun b => ⟨b, .pos, .equiv d r l, each [L b .pos a]⟩) ++
      trans.flatMap (fun v =>
        A.bounds.map fun b => ⟨b, .pos, .equiv d l v, each [L b .pos a, L b .pos (.equiv d r v)]⟩) ++
      (bif decide (l = r) then [] else congruenceInsts A U d l r)
  | _ => []

/-- Cover-Gluing: `(B, p, A)` from `Live (Bᵢ, p, A)` for every cell of a minimal witnessed cover
`{Bᵢ} ▷ B` other than `{B}` (reading-minimal-witnessed-covers). -/
def gluingInsts (A : BoundaryAlgebra N) (U : List (Item N)) : List (Inst N) :=
  A.bounds.flatMap fun b => (A.minimalCovers b).flatMap fun cells =>
    bif decide (cells = [b]) then []
    else U.flatMap fun a => pols.map fun p => ⟨b, p, a, cells.map fun c => [[L c p a]]⟩

/-- The recorded theorem `t` is in force (item 14, Theorem row): every base observation it names is
still in `G±`, the very observation, `id` included, and every cover it names is witnessed. -/
def RecordedTheorem.inForce (σ : State N) (t : RecordedTheorem N) : Bool :=
  t.bases.all (fun o => memB o σ.observations) && t.covers.all (fun c => σ.alg.witnessed c.1 c.2)

/-- The premises of a recorded theorem's rule: the record of each base observation it names, and
each ground it requires as a `Live` premise. -/
def RecordedTheorem.prems (t : RecordedTheorem N) : List (Prem N) :=
  t.bases.map (fun o => R o.b o.p o.item.canon) ++ t.grounds.map (fun g => L g.b g.p g.item.canon)

/-- The instance of a recorded theorem: its conclusion, from its premises. -/
def RecordedTheorem.inst (t : RecordedTheorem N) : Inst N := ⟨t.b, t.p, t.item.canon, each t.prems⟩

/-- The boundaries one boundary move of the proof checker reaches from `c`, read from a conclusion
towards its premises: a boundary of `𝔅(Σ)` that `c` refines (Weaken-Boundary, and the meet that
Implies-Elim, And-Intro and Equiv-Subst conclude on, which refines the boundaries of their premises),
or a cell in `𝔅(Σ)` of a cover of `c` that `covs` names (Cover-Glue, Or-Cover-Intro). Every other
rule of the checker concludes on the boundary of its premises. -/
def climbStep (A : BoundaryAlgebra N) (covs : List (N × List N)) (c : N) : List N :=
  A.bounds.filter (fun d => A.refines c d) ++
    (covs.filter fun cv => decide (cv.1 = c)).flatMap fun cv => cv.2.filter fun d => memB d A.bounds

/-- The boundaries that at most `n` rounds of `climbStep` reach from `S`. -/
def climbFrom (A : BoundaryAlgebra N) (covs : List (N × List N)) : Nat → List N → List N
  | 0, S => S
  | n + 1, S => climbFrom A covs n (S ++ (S.flatMap (climbStep A covs)).filter fun d => !memB d S)

/-- Every premise of `t` lies on a boundary that boundary moves through the covers `t` names reach
from `t`'s boundary, as for a theorem the proof checker admits: a derivation reaches its conclusion
from each leaf by such moves read backwards. A shortest such path visits each boundary of `𝔅(Σ)` at
most once, so `|𝔅(Σ)| + 1` rounds find it. -/
def RecordedTheorem.chained (A : BoundaryAlgebra N) (t : RecordedTheorem N) : Bool :=
  let reach := climbFrom A t.covers (A.bounds.length + 1) [t.b]
  t.prems.all fun pr => memB pr.b reach

/-- Theorem: `(B, p, A)` for a recorded theorem in force, with the records of the base observations
it names as record premises and the grounds it requires as `Live` premises. Retracting a named
observation or withdrawing a named cover takes it out of force, even when the same fact is
recorded otherwise. -/
def thmInsts (σ : State N) : List (Inst N) :=
  σ.theorems.filterMap fun t => bif t.inForce σ then some t.inst else none

/-- The instances of the Theorem row are those of the recorded theorems in force. -/
theorem mem_thmInsts {σ : State N} {i : Inst N} :
    i ∈ thmInsts σ ↔ ∃ t ∈ σ.theorems, t.inForce σ = true ∧ i = t.inst := by
  unfold thmInsts
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases hf : t.inForce σ <;> simp only [hf, Bool.cond_false, Bool.cond_true] at h
    · cases h
    · cases h
      exact ⟨t, ht, hf, rfl⟩
  · rintro ⟨t, ht, hf, rfl⟩
    exact ⟨t, ht, by simp only [hf, Bool.cond_true]⟩

/-- Structural, reflection values: `(B, p, R)` on every boundary `B` of `𝔅(Σ)` for the value `p` of
the reflection `R`, with no premise, as the kernel emits it (`refl-eval`). -/
def reflInsts (σ : State N) : List (Inst N) :=
  σ.alg.bounds.flatMap fun b => σ.reflections.map fun v => ⟨b, v.1, v.2.canon, []⟩

/-- Every rule instance of item 14's table for `σ` over the universe `U`. -/
def instances (σ : State N) (U : List (Item N)) : List (Inst N) :=
  baseInsts σ ++ structuralInsts σ ++ heredityInsts σ.alg U ++ U.flatMap (shapeInsts σ U) ++
    incompInsts σ ++ U.flatMap (equivInsts σ.alg U) ++ gluingInsts σ.alg U ++ thmInsts σ ++
    reflInsts σ

/-- `Π(Σ)` over the universe `U`. -/
def piOn (σ : State N) (U : List (Item N)) : Program (PiAtom N) :=
  (instances σ U).flatMap (instRules σ.alg.bounds U) ++ collRules σ.alg.bounds U ++
    obsRules σ.alg U

/-- The rules of an instance when queries are evaluated above `Σ` (item 14, Atoms): an instance whose
conclusion lies in the lower stratum `U₀` takes every premise from `U₀`, so its rules are those over
the items of `U` that `U₀` holds; any other instance keeps its rules over `U`. -/
def instRules₂ (Bs : List N) (U₀ U : List (Item N)) (i : Inst N) : Program (PiAtom N) :=
  bif memB i.a U₀ then instRules Bs (U.filter fun a => memB a U₀) i else instRules Bs U i

/-- `Π(Σ)` over the universe `U` with the lower stratum `U₀`: the rules of `piOn σ U` less those
whose head lies over `U₀` and one of whose premises does not (`mem_piOn₂_iff`). -/
def piOn₂ (σ : State N) (U₀ U : List (Item N)) : Program (PiAtom N) :=
  (instances σ U).flatMap (instRules₂ σ.alg.bounds U₀ U) ++ collRules σ.alg.bounds U ++
    obsRules σ.alg U

/-- `Π(Σ)` for the queried items `Q`, evaluated above `Σ`: the lower stratum is `U(Σ, ∅)`. With
`Q = []` the two strata coincide and `pi σ []` is `piOn σ (univ σ [])` (`piOn₂_self`). -/
def pi (σ : State N) (Q : List (Item N)) : Program (PiAtom N) := piOn₂ σ (univ σ []) (univ σ Q)

/-! ## Ambiguous meets and the checked entry point -/

/-- A Scoped Cut instance over a pair whose meet is ambiguous: `Live (b1, +, ant)` and
`Live (b2, +, imp)`, where `imp` is `ant → C`. -/
structure AmbiguousCut (N : Type) where
  b1 : N
  b2 : N
  ant : Item N
  imp : Item N
  deriving Repr

/-- The Scoped Cut instances that `pi` leaves out because their meet is ambiguous. A cut whose
consequent lies in the lower stratum `U₀` while its antecedent or its conditional does not is no
instance at all (item 14, Atoms), so it needs no meet and is not listed. -/
def ambiguousCuts (A : BoundaryAlgebra N) (U₀ U : List (Item N)) : List (AmbiguousCut N) :=
  U.flatMap fun a =>
    match a with
    | .imp x c =>
      bif !memB c U₀ || (memB x U₀ && memB a U₀) then
        A.bounds.flatMap fun b1 => A.bounds.filterMap fun b2 =>
          match A.meet b1 b2 with
          | .ambiguous => some ⟨b1, b2, x, a⟩
          | _ => none
      else []
    | _ => []

/-- Why `evalPi` gives no program. -/
inductive PiError (N : Type) where
  /-- An observation on a boundary outside `𝔅(Σ)`. -/
  | observationBoundary (b : N)
  /-- `+⊥` observed, which item 12 excludes (reading-invalid-states-rejected). -/
  | positiveBottom (b : N)
  | incompatibilityBoundary (b : N)
  | collapseBoundary (b : N)
  /-- A recorded theorem on a boundary outside `𝔅(Σ)`, which the kernel's `recordTheorem`
  refuses. -/
  | theoremBoundary (b : N)
  /-- A recorded theorem `+⊥`, which `recordTheorem` refuses (item 12). -/
  | positiveBottomTheorem (b : N)
  /-- A recorded theorem names a cover whose boundary or a cell lies outside `𝔅(Σ)`, which
  `recordTheorem` refuses. -/
  | theoremCoverBoundary (b : N)
  /-- A recorded theorem one of whose premises lies on a boundary that no boundary move of the proof
  checker reaches from the theorem's boundary through the covers it names
  (`RecordedTheorem.chained`): no derivation the checker admits gives it, so the state is not a
  valid `Σ` (reading-invalid-states-rejected). -/
  | unchainedTheorem (b : N)
  /-- A cover the provider lists among the ⊆-minimal witnessed covers of a boundary of `𝔅(Σ)`
  (`BoundaryAlgebra.covers`) that item 5's judgment (`BoundaryAlgebra.witnessed`) does not take as
  witnessed: the two describe no one valid `Σ` (reading-invalid-states-rejected). -/
  | unwitnessedCover (b : N)
  /-- A closure of a domain not declared in `Σ`. -/
  | closedDomain (d : N)
  /-- A slot closure over a domain not declared in `Σ`. -/
  | slotDomain (d : N)
  /-- An item of `Σ` or `Q` names, at any depth, a boundary not declared in `Σ` (item 14,
  Universe; reading-invalid-states-rejected). -/
  | itemBoundary (d : N)
  /-- An item of `Σ` or `Q` with a variable not bound by an enclosing quantifier. -/
  | notLocallyClosed (a : Item N)
  /-- `univ σ Q` is not closed under one more round. -/
  | notConverged
  /-- Two boundaries of `𝔅(Σ)` are known to overlap at a meet outside `𝔅(Σ)`. Item 4 makes the
  meet of a known overlap one of the pair, a registered meet or the one maximal common
  sub-boundary, a declared boundary other than `⊥_B` and so a member of `𝔅(Σ)` (reading-top-in-boundary-set and reading-overlap-from-meet-status): the
  algebra describes no valid `Σ` (reading-invalid-states-rejected). -/
  | meetOutside (b1 b2 m : N)
  /-- Scoped Cut instances that need an ambiguous meet (reading-ambiguous-meet-error and reading-cut-needs-ambiguous-meet): every instance over an ambiguous
  pair whose `Live` premises are both true in `Γ(∅)`. -/
  | ambiguousMeet (cuts : List (AmbiguousCut N))
  deriving Repr

/-- The boundaries an item names at any depth: the subscript of `≈`, the domain of a quantifier,
the boundary of a reflection, and those that its sub-items name, the body and the constraint of a
quantifier and the target of a reflection included. Every member of `univ σ Q` names only
boundaries that an item of `Σ` or `Q` names, since instances and congruence rewrites put handles,
not boundaries, in place of terms. -/
def Item.boundaries : Item N → List N
  | .atom _ _ => []
  | .bot => []
  | .equiv d _ _ => [d]
  | .flip a => a.boundaries
  | .and a c => a.boundaries ++ c.boundaries
  | .or a c => a.boundaries ++ c.boundaries
  | .imp a c => a.boundaries ++ c.boundaries
  | .quant _ d body => d :: body.boundaries
  | .quantC _ d body δ => d :: (body.boundaries ++ δ.boundaries)
  | .refl _ _ b _ t => b :: t.boundaries
  | .ref _ => []

/-- Why the recorded theorem `t` is refused, if it is: as the kernel's `recordTheorem` refuses it, a
boundary outside `𝔅(Σ)`, `+⊥`, or a named cover whose boundary or a cell lies outside `𝔅(Σ)`; and
a premise that the theorem's boundary does not reach (`RecordedTheorem.chained`). -/
def RecordedTheorem.check (A : BoundaryAlgebra N) (t : RecordedTheorem N) : Option (PiError N) :=
  bif !memB t.b A.bounds then some (.theoremBoundary t.b)
  else bif decide (t.p = .pos) && decide (t.item = .bot) then some (.positiveBottomTheorem t.b)
  else match (t.covers.flatMap fun c => c.1 :: c.2).find? fun d => !memB d A.bounds with
    | some d => some (.theoremCoverBoundary d)
    | none => bif t.chained A then none else some (.unchainedTheorem t.b)

/-- Rejects a state that is not a valid `Σ` (reading-invalid-states-rejected), has an item that is not closed, or has an item
that names a boundary not declared in `Σ` (item 14, Universe; reading-invalid-states-rejected). A recorded theorem is checked as
the kernel's `recordTheorem` checks it, and its premises are reached as the proof checker reaches
them (`RecordedTheorem.check`); its item and the items of its grounds are tracked, and checked with the
other tracked items. Every cover the provider lists is judged witnessed (`unwitnessedCover`). -/
def checkState (σ : State N) (Q : List (Item N)) : Except (PiError N) Unit := do
  if let some e := σ.theorems.findSome? (RecordedTheorem.check σ.alg) then throw e
  if let some b := σ.alg.bounds.find? (fun b => !(σ.alg.covers b).all (σ.alg.witnessed b)) then
    throw (.unwitnessedCover b)
  let A := σ.alg
  for o in σ.observations do
    unless memB o.b A.bounds do throw (.observationBoundary o.b)
    if o.p = .pos ∧ o.item = .bot then throw (.positiveBottom o.b)
  for c in σ.incompatibilities do
    unless memB c.b A.bounds do throw (.incompatibilityBoundary c.b)
  for c in σ.collapses do
    unless memB c.b A.bounds do throw (.collapseBoundary c.b)
  for d in σ.closed do
    unless A.declared d do throw (.closedDomain d)
  for p in σ.slotClosed do
    unless A.declared p.1 do throw (.slotDomain p.1)
  for a in σ.tracked ++ Q do
    unless a.lcAt 0 do throw (.notLocallyClosed a)
  for a in σ.tracked ++ Q do
    for d in a.boundaries do
      unless A.declared d do throw (.itemBoundary d)

/-- The Scoped Cut instances over ambiguous pairs whose `Live` premises are both in `G`. -/
def firingCuts (A : BoundaryAlgebra N) (U₀ U : List (Item N)) (G : List (PiAtom N)) :
    List (AmbiguousCut N) :=
  (ambiguousCuts A U₀ U).filter fun cut =>
    memB (PiAtom.live cut.b1 .pos cut.ant) G && memB (PiAtom.live cut.b2 .pos cut.imp) G

/-- The checks of `evalPi` on `σ`, `Q`, the lower stratum `U₀ = univ σ []`, the universe
`U = univ σ Q` and the program `P = piOn₂ σ U₀ U`. -/
def checkPi (σ : State N) (Q : List (Item N)) (U₀ U : List (Item N)) (P : Program (PiAtom N)) :
    Except (PiError N) Unit := do
  checkState σ Q
  let A := σ.alg
  for b1 in A.bounds do
    for b2 in A.bounds do
      match A.meet b1 b2 with
      | .overlap m => unless memB m A.bounds do throw (.meetOutside b1 b2 m)
      | _ => pure ()
  unless subB (growU A A.allHandles U₀) U₀ do throw .notConverged
  unless subB (growU A A.allHandles U) U do throw .notConverged
  let cuts := firingCuts A U₀ U (gamma P [])
  unless cuts.isEmpty do throw (.ambiguousMeet cuts)

/-- The checked `Π(Σ)`: an error for an invalid state or an item of `Σ` or `Q` that names a
boundary not declared in `Σ`, for a known overlap of two boundaries of
`𝔅(Σ)` at a meet outside it, for a universe `U(Σ, Q)` or a lower stratum `U(Σ, ∅)` that did not
close within its fuel, or for the Scoped Cut instances over ambiguous pairs whose `Live` premises
are both true in `Γ(∅)` (item 14, Role; reading-ambiguous-meet-error and reading-cut-needs-ambiguous-meet); otherwise `pi σ Q` (`evalPi_ok`).

Item 14 names three other places that need a meet: the reporting of `OverlapUnknown`, the
judgment of a registered cover, and a base change. None is part of `Π(Σ)`: the covers stand behind
`BoundaryAlgebra.covers`, whose provider judges them, and the reporting reads the model. -/
def evalPi (σ : State N) (Q : List (Item N)) : Except (PiError N) (Program (PiAtom N)) :=
  let U₀ := univ σ []
  let U := univ σ Q
  let P := piOn₂ σ U₀ U
  (checkPi σ Q U₀ U P).map fun _ => P

/-- A program `evalPi` returns is `pi σ Q`, so what holds of `pi σ Q` holds of the program the
`pieval` executable evaluates. -/
theorem evalPi_ok {σ : State N} {Q : List (Item N)} {P : Program (PiAtom N)}
    (h : evalPi σ Q = .ok P) : P = pi σ Q := by
  unfold evalPi at h
  dsimp only at h
  cases hc : checkPi σ Q (univ σ []) (univ σ Q) (piOn₂ σ (univ σ []) (univ σ Q)) with
  | error e => rw [hc] at h; cases h
  | ok u => rw [hc] at h; cases h; rfl

end Instances

end ULFormal.Pi
