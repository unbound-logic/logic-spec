import ULFormal.Pi.MT7

/-!
# MT-11: runs without gating steps

`spec/metatheory.md` MT-11, for the transitions model of MT-7, whose transitions are the
constructors of `Step` in `ULFormal.Pi.Refine`. CORE-21 (`spec/core.md` §2 item 7) gives the
claimant only `RefineBoundary` and the recording of a checked theorem; MT-11 states what a run of
such steps keeps.

* **Kinds of steps** (`Kind`, `StepK`). `Kind` names the ten constructors of `Step` other than
  `reflect`. `StepK k σ σ'` is a step of `Step` labelled with its constructor, `none` for `reflect`:
  the same constructors with the same premises, so `StepK.toStep` and `Step.toStepK` show that the
  labelled steps are exactly the steps of `Step`. A `Prop` step cannot be asked for its
  constructor, so the label is an index.
* **The sets `S`** (`NoGating`). `S` is a predicate on `Kind`, so it holds no `reflect`; `NoGating S`
  says it holds none of `retract`, `withdraw`, `constrain`, `collapse`, `close`, `closeSlot` and
  `declare`.
* **Runs** (`ReachBy`, `InRun`). `ReachBy S σ σ'` is a finite sequence of labelled steps from `σ` to
  `σ'`, each of a kind in `S` or a `reflect`; `ReachBy.toReach` gives MT-7's `Reach`.
* **(0)** (`pi_mt11_step`). One step of a kind in `S`, or a `reflect`, keeps the boundary
  algebra, the closed domains, the slot closures, the incompatibilities and the collapses
  (`KeepsFrame`), keeps every observation, and keeps exactly the observations unless it is an
  `observe`. It has no run premise, so it holds of such a step wherever steps of other kinds come
  before or after it; and a step that changes one of the five fields has a kind outside `S`
  (`pi_mt11_step_outside`).
* **(a)** (`pi_mt11_a_keeps`, `pi_mt11_a`). After a run, every observation and every tracked item
  of `σ` is one of `σ'`; so a base counterexample of `σ` that refutes an unconstrained universal
  on `B` (MT-7 (1), `pi_counterexample_refutes`) gives its `-` record in every well-founded model
  of `Π(σ')`, for every query that holds the universal, and for every query at all when `σ` tracks
  it. Unlike `pi_mt7_non_erasure`, no premise says the counterexample is still in force: (0) gives
  it.
* **(b)** (`pi_mt11_b`, `pi_mt11_b_enumeration`, `pi_mt11_b_enumeration_c`, `pi_mt11_b_covers`).
  After a run, `σ'` has the frame of `σ`. So the rules `Π(σ')` keys by the shape of an item are
  those of `σ` (`shapeInsts_frame`): for a quantifier over a domain that `σ` closes neither whole
  nor by a slot closure they are the rules with the enumeration instance switched off, and the
  covers, their judgment, the minimal witnessed covers and the Cover-Gluing rules are those of `σ`.
* **(c)** (`pi_mt11_c`). If `S` holds no `observe`, a run keeps exactly the observations.
* **The claimant** (`Claimant`, `pi_mt11_claimant`, `pi_mt11_claimant_no_observe`,
  `pi_mt11_claimant_run`). `refine` and `recordTheorem` form such an `S`, with no `observe`.

The transition kinds of the reference kernel (`src/rights.ts`), the transitions of `spec/core.md`
§2 item 7, and the kinds here:

| kernel kind | transition | `Kind` |
| --- | --- | --- |
| `observe-positive`, `observe-negative` | `Observe⁺`, `Observe⁻` | `observe` |
| `retract` | `Retract` | `retract` |
| `refine-boundary` | `RefineBoundary` | `refine` |
| `constrain-incompatibility` | `Constrain` (an incompatibility) | `constrain` |
| `constrain-collapse` | `Constrain` (a structural collapse) | `collapse` |
| `close-domain` | `CloseDomain` | `close` |
| `close-slot` | `CloseSlot` | `closeSlot` |
| `withdraw-incompatibility`, `withdraw-collapse`, `withdraw-cover`, `withdraw-closure` | `Withdraw` | `withdraw` |
| `declare-boundary`, `declare-disjointness`, `declare-meet`, `declare-cover`, `witness-cover` | `Declare`, `WitnessCover` | `declare` |
| `record-theorem` | a recorded theorem (§3 item 12) | `recordTheorem` |
| none | the values and the links of the stage-indexed reflections | `reflect` (`none`) |

Lean's one `declare`, `σ.alg.Grows A'`, takes every `Declare` and `WitnessCover`.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-- The constructors of `Step` other than `reflect`. -/
inductive Kind where
  | observe
  | retract
  | withdraw
  | refine
  | constrain
  | collapse
  | close
  | closeSlot
  | declare
  | recordTheorem
  deriving DecidableEq, Repr

/-- A step labelled `k` may be in a run of `S`: `none` (a `reflect`) always, `some k` when `S k`. -/
def InRun (S : Kind → Prop) : Option Kind → Prop
  | none => True
  | some k => S k

/-- `S` holds none of `retract`, `withdraw`, `constrain`, `collapse`, `close`, `closeSlot` and
`declare`: the counterparts of `Retract`, `Withdraw`, `Constrain` (an incompatibility or a
structural collapse), `CloseDomain`, `CloseSlot`, and `Declare` with `WitnessCover`. -/
def NoGating (S : Kind → Prop) : Prop :=
  ¬ S .retract ∧ ¬ S .withdraw ∧ ¬ S .constrain ∧ ¬ S .collapse ∧ ¬ S .close ∧ ¬ S .closeSlot ∧
    ¬ S .declare

/-- `σ₂` has the boundary algebra, the closed domains, the slot closures, the incompatibilities and
the collapses of `σ₁`. -/
structure KeepsFrame (σ₁ σ₂ : State N) : Prop where
  alg : σ₂.alg = σ₁.alg
  closed : σ₂.closed = σ₁.closed
  slotClosed : σ₂.slotClosed = σ₁.slotClosed
  incompatibilities : σ₂.incompatibilities = σ₁.incompatibilities
  collapses : σ₂.collapses = σ₁.collapses

theorem KeepsFrame.refl (σ : State N) : KeepsFrame σ σ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem KeepsFrame.trans {σ₁ σ₂ σ₃ : State N} (h₁ : KeepsFrame σ₁ σ₂) (h₂ : KeepsFrame σ₂ σ₃) :
    KeepsFrame σ₁ σ₃ :=
  ⟨h₂.alg.trans h₁.alg, h₂.closed.trans h₁.closed, h₂.slotClosed.trans h₁.slotClosed,
    h₂.incompatibilities.trans h₁.incompatibilities, h₂.collapses.trans h₁.collapses⟩

/-- The kinds the claimant holds under CORE-21: `RefineBoundary` and a recorded theorem. -/
def Claimant : Kind → Prop
  | .refine => True
  | .recordTheorem => True
  | _ => False

/-- The claimant's kinds form an `S` of MT-11. -/
theorem pi_mt11_claimant : NoGating Claimant :=
  ⟨fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h⟩

/-- The claimant holds no `observe`, so (c) applies to its runs. -/
theorem pi_mt11_claimant_no_observe : ¬ Claimant .observe := fun h => h

section Steps

variable [DecidableEq N] [Ord N]

/-- A step of `Step` labelled with its constructor: `some k` for the constructor `k`, `none` for
`reflect`. The constructors and their premises are those of `Step`. -/
inductive StepK : Option Kind → State N → State N → Prop where
  | observe (σ : State N) (o : Observation N) : StepK (some .observe) σ (σ.observe o)
  | retract (σ : State N) (i : Nat) : StepK (some .retract) σ (σ.retract i)
  | withdraw (σ : State N) (c : Constraint N) : StepK (some .withdraw) σ (σ.withdraw c)
  | refine (σ : State N) (r : Refinement N) (h : m1m2 σ r = true) :
      StepK (some .refine) σ (σ.refine r)
  | constrain (σ : State N) (c : Incompatibility N) :
      StepK (some .constrain) σ { σ with incompatibilities := σ.incompatibilities ++ [c] }
  | collapse (σ : State N) (c : Collapse N) :
      StepK (some .collapse) σ { σ with collapses := σ.collapses ++ [c] }
  | close (σ : State N) (d : N) : StepK (some .close) σ { σ with closed := σ.closed ++ [d] }
  | closeSlot (σ : State N) (d : N) (u : Item N) :
      StepK (some .closeSlot) σ { σ with slotClosed := σ.slotClosed ++ [(d, u)] }
  | declare (σ : State N) (A' : BoundaryAlgebra N) (ts : List N) (h : σ.alg.Grows A') :
      StepK (some .declare) σ { σ with alg := A', targets := σ.targets ++ ts }
  | recordTheorem (σ : State N) (t : RecordedTheorem N) :
      StepK (some .recordTheorem) σ { σ with theorems := σ.theorems ++ [t] }
  | reflect (σ : State N) (vs : List (Pol × Item N)) (ls : List (Lit N × Item N))
      (gs : Refinement N → Gate N) :
      StepK none σ { σ with reflections := vs, reflectionLinks := ls, gate := gs }

/-- A labelled step is a step of `Step`. -/
theorem StepK.toStep {k : Option Kind} {σ σ' : State N} (h : StepK k σ σ') : Step σ σ' := by
  cases h with
  | observe σ o => exact .observe σ o
  | retract σ i => exact .retract σ i
  | withdraw σ c => exact .withdraw σ c
  | refine σ r h => exact .refine σ r h
  | constrain σ c => exact .constrain σ c
  | collapse σ c => exact .collapse σ c
  | close σ d => exact .close σ d
  | closeSlot σ d u => exact .closeSlot σ d u
  | declare σ A' ts h => exact .declare σ A' ts h
  | recordTheorem σ t => exact .recordTheorem σ t
  | reflect σ vs ls gs => exact .reflect σ vs ls gs

/-- Every step of `Step` is a labelled step. -/
theorem Step.toStepK {σ σ' : State N} (h : Step σ σ') : ∃ k, StepK k σ σ' := by
  cases h with
  | observe o => exact ⟨_, .observe σ o⟩
  | retract i => exact ⟨_, .retract σ i⟩
  | withdraw c => exact ⟨_, .withdraw σ c⟩
  | refine r h => exact ⟨_, .refine σ r h⟩
  | constrain c => exact ⟨_, .constrain σ c⟩
  | collapse c => exact ⟨_, .collapse σ c⟩
  | close d => exact ⟨_, .close σ d⟩
  | closeSlot d u => exact ⟨_, .closeSlot σ d u⟩
  | declare A' ts h => exact ⟨_, .declare σ A' ts h⟩
  | recordTheorem t => exact ⟨_, .recordTheorem σ t⟩
  | reflect vs ls gs => exact ⟨_, .reflect σ vs ls gs⟩

/-- A run of `S` from `σ` to `σ'`: finitely many labelled steps, each of a kind in `S` or a
`reflect`. -/
inductive ReachBy (S : Kind → Prop) : State N → State N → Prop where
  | refl (σ : State N) : ReachBy S σ σ
  | tail {σ σ' σ'' : State N} {k : Option Kind} :
      ReachBy S σ σ' → StepK k σ' σ'' → InRun S k → ReachBy S σ σ''

/-- A run of `S` is a run of MT-7. -/
theorem ReachBy.toReach {S : Kind → Prop} {σ σ' : State N} (h : ReachBy S σ σ') : Reach σ σ' := by
  induction h with
  | refl => exact .refl _
  | tail _ hs _ ih => exact .tail ih hs.toStep

/-- **MT-11 (0), one step keeps the frame.** A step of a kind in `S`, or a `reflect`, leaves the
boundary algebra, the closed domains, the slot closures, the incompatibilities and the collapses as
they are; every observation of `σ₁` is one of `σ₂`, and unless the step is an `observe`, `σ₂` has
exactly the observations of `σ₁`. -/
theorem pi_mt11_step {S : Kind → Prop} {k : Option Kind} {σ₁ σ₂ : State N} (hS : NoGating S)
    (h : StepK k σ₁ σ₂) (hk : InRun S k) :
    KeepsFrame σ₁ σ₂ ∧ (∀ o ∈ σ₁.observations, o ∈ σ₂.observations) ∧
      (k ≠ some .observe → σ₂.observations = σ₁.observations) := by
  cases h with
  | observe =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h => List.mem_append_left _ h, fun hne => (hne rfl).elim⟩
  | retract => exact (hS.1 hk).elim
  | withdraw => exact (hS.2.1 hk).elim
  | refine => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h => h, fun _ => rfl⟩
  | constrain => exact (hS.2.2.1 hk).elim
  | collapse => exact (hS.2.2.2.1 hk).elim
  | close => exact (hS.2.2.2.2.1 hk).elim
  | closeSlot => exact (hS.2.2.2.2.2.1 hk).elim
  | declare => exact (hS.2.2.2.2.2.2 hk).elim
  | recordTheorem => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h => h, fun _ => rfl⟩
  | reflect => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h => h, fun _ => rfl⟩

/-- (0) read the other way: a step that changes the boundary algebra, the closed domains, the slot
closures, the incompatibilities or the collapses is of a kind outside `S`, and not a `reflect`. -/
theorem pi_mt11_step_outside {S : Kind → Prop} {k : Option Kind} {σ₁ σ₂ : State N}
    (hS : NoGating S) (h : StepK k σ₁ σ₂) (hch : ¬ KeepsFrame σ₁ σ₂) :
    ∃ k', k = some k' ∧ ¬ S k' := by
  cases k with
  | none => exact (hch (pi_mt11_step hS h trivial).1).elim
  | some k' => exact ⟨k', rfl, fun hk => hch (pi_mt11_step hS h hk).1⟩

/-- **MT-11 (b).** After a run of `S`, `σ'` has the boundary algebra, the closed domains, the slot
closures, the incompatibilities and the collapses of `σ`. -/
theorem pi_mt11_b {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S) (h : ReachBy S σ σ') :
    KeepsFrame σ σ' := by
  induction h with
  | refl => exact KeepsFrame.refl _
  | tail _ hs hk ih => exact ih.trans (pi_mt11_step hS hs hk).1

/-- **MT-11 (a), first sentence.** After a run of `S`, every observation of `σ` is an observation
of `σ'`, and every item `σ` tracks, `σ'` tracks. -/
theorem pi_mt11_a_keeps {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S)
    (h : ReachBy S σ σ') :
    (∀ o ∈ σ.observations, o ∈ σ'.observations) ∧ ∀ x ∈ σ.tracked, x ∈ σ'.tracked := by
  induction h with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | tail _ hs hk ih =>
    exact ⟨fun o ho => (pi_mt11_step hS hs hk).2.1 o (ih.1 o ho),
      fun x hx => hs.toStep.tracked_sub x (ih.2 x hx)⟩

/-- **MT-11 (a), no base refutation of an unconstrained universal stops being derived.** Let the
base observation `o = Observe⁻(B₀, A(w))` of `σ` be a counterexample to `∀(x : D) A(x)` on `B`:
`B ⊑ B₀`, both in `𝔅(Σ)`, `w ∈ Dom(D)`. After a run of `S`, the record `rec(B, -, ∀(x : D) A(x))` is
true in every well-founded model of `Π(σ')`, for every query `Q` that holds the universal, and for
every query at all when `σ` tracks it. This keeps the `-` record, not the verdict. -/
theorem pi_mt11_a {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S) (h : ReachBy S σ σ')
    {o : Observation N} {B d w : N} {body : Item N}
    (Q : List (Item N)) (hu : Item.quant .all d body ∈ Q ++ σ.tracked)
    (ho : o ∈ σ.observations) (hop : o.p = .neg)
    (hB : B ∈ σ.alg.bounds) (hob : o.b ∈ σ.alg.bounds) (href : σ.alg.refines B o.b = true)
    (hw : w ∈ σ.alg.handles d) (hinst : (body.canon.open w).canon = o.item.canon)
    {M : Interp (PiAtom N)} (hM : IsWFM (pi σ' Q) M) :
    M.tru (.record B .neg (Item.quant .all d body).canon) := by
  have hk := pi_mt11_a_keeps hS h
  have ha := (pi_mt11_b hS h).alg
  have hu' : Item.quant .all d body ∈ Q ++ σ'.tracked :=
    List.mem_append.mpr ((List.mem_append.mp hu).imp id (hk.2 _))
  exact pi_counterexample_refutes hM hu' (hk.1 _ ho) hop (by rw [ha]; exact hB)
    (by rw [ha]; exact hob) (by rw [ha]; exact href) (by rw [ha]; exact hw) hinst

/-- **MT-11 (c), without `observe`, the observations do not change.** If `S` holds no `observe`,
a run of `S` keeps exactly the observations of `σ`. -/
theorem pi_mt11_c {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S) (hno : ¬ S .observe)
    (h : ReachBy S σ σ') : σ'.observations = σ.observations := by
  induction h with
  | refl => rfl
  | tail _ hs hk ih =>
    refine ((pi_mt11_step hS hs hk).2.2 ?_).trans ih
    rintro rfl
    exact hno hk

/-- The rules `Π` keys by the shape of an item read the state only through its boundary algebra,
its closed domains and its slot closures. -/
theorem shapeInsts_frame {σ σ' : State N} (ha : σ'.alg = σ.alg) (hc : σ'.closed = σ.closed)
    (hs : σ'.slotClosed = σ.slotClosed) (U : List (Item N)) (a : Item N) :
    shapeInsts σ' U a = shapeInsts σ U a := by
  have hg : quantGate σ' = quantGate σ := by
    funext k d x
    cases k <;> simp only [quantGate, State.slotD, ha, hc, hs]
  unfold shapeInsts
  rw [ha, hg]

/-- The gate of the enumerative rules is off over a domain that `σ` closes neither whole nor by a
slot closure. -/
theorem quantGate_eq_false {σ : State N} {d : N} (hd : d ∉ σ.closed)
    (hs : ∀ p ∈ σ.slotClosed, p.1 ≠ d) (k : QKind) (a : Item N) : quantGate σ k d a = false := by
  have hsl : σ.slotD d a = false := by
    unfold State.slotD
    refine List.any_eq_false.mpr fun p hp hpe => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
    exact hs p hp hpe.1
  cases k
  · show ((memB d σ.closed || σ.slotD d a) && !decide (d = σ.alg.bot)) = false
    rw [memB_false.mpr hd, hsl, Bool.false_or, Bool.false_and]
  · show (memB d σ.closed && !decide (d = σ.alg.bot)) = false
    rw [memB_false.mpr hd, Bool.false_and]

/-- **MT-11 (b), no enumeration instance.** After a run of `S`, the rules of `Π(σ')` for
`∀(x : D) A(x)` or `∃(x : D) A(x)` over a domain `D` that `σ` closes neither whole nor by a slot
closure are those of `quantInsts` with the enumeration instance switched off (its gate `false`),
over the boundaries and handles of `σ`. -/
theorem pi_mt11_b_enumeration {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S)
    (h : ReachBy S σ σ') {d : N} (hd : d ∉ σ.closed) (hs : ∀ p ∈ σ.slotClosed, p.1 ≠ d)
    (U : List (Item N)) (k : QKind) (body : Item N) :
    shapeInsts σ' U (.quant k d body) =
      σ.alg.bounds.flatMap fun b =>
        quantInsts b (.quant k d body) k false
          ((σ.alg.handles d).map fun h => ((body.open h).canon, none)) := by
  have hf := pi_mt11_b hS h
  rw [shapeInsts_frame hf.alg hf.closed hf.slotClosed]
  unfold shapeInsts
  dsimp only
  rw [quantGate_eq_false hd hs]

/-- **MT-11 (b), no enumeration instance**, for a quantifier over `D ⊓ [δ]`. -/
theorem pi_mt11_b_enumeration_c {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S)
    (h : ReachBy S σ σ') {d : N} (hd : d ∉ σ.closed) (hs : ∀ p ∈ σ.slotClosed, p.1 ≠ d)
    (U : List (Item N)) (k : QKind) (body δ : Item N) :
    shapeInsts σ' U (.quantC k d body δ) =
      σ.alg.bounds.flatMap fun b =>
        quantInsts b (.quantC k d body δ) k false
          ((σ.alg.handles d).map fun h => ((body.open h).canon, some (δ.open h).canon)) := by
  have hf := pi_mt11_b hS h
  rw [shapeInsts_frame hf.alg hf.closed hf.slotClosed]
  unfold shapeInsts
  dsimp only
  rw [quantGate_eq_false hd hs]

/-- **MT-11 (b), no new cover.** After a run of `S`, the covers listed, their judgment as
witnessed, the minimal witnessed covers (which `∨`-introduction reads) and the Cover-Gluing rules
of `Π(σ')` are those of `σ`. -/
theorem pi_mt11_b_covers {S : Kind → Prop} {σ σ' : State N} (hS : NoGating S)
    (h : ReachBy S σ σ') :
    (∀ b, σ'.alg.covers b = σ.alg.covers b) ∧
      (∀ b cells, σ'.alg.witnessed b cells = σ.alg.witnessed b cells) ∧
      (∀ b, σ'.alg.minimalCovers b = σ.alg.minimalCovers b) ∧
      ∀ U, gluingInsts σ'.alg U = gluingInsts σ.alg U := by
  have ha := (pi_mt11_b hS h).alg
  exact ⟨fun _ => by rw [ha], fun _ _ => by rw [ha], fun _ => by rw [ha], fun _ => by rw [ha]⟩

/-- **MT-11 for the claimant.** A run of the claimant's kinds keeps the frame and exactly the
observations, and tracks every item `σ` tracks. -/
theorem pi_mt11_claimant_run {σ σ' : State N} (h : ReachBy Claimant σ σ') :
    KeepsFrame σ σ' ∧ σ'.observations = σ.observations ∧ ∀ x ∈ σ.tracked, x ∈ σ'.tracked :=
  ⟨pi_mt11_b pi_mt11_claimant h, pi_mt11_c pi_mt11_claimant pi_mt11_claimant_no_observe h,
    (pi_mt11_a_keeps pi_mt11_claimant h).2⟩

end Steps

end ULFormal.Pi
