import ULFormal.Pi.Boundary

/-!
# An inquiry state `Σ`

The parts of `Σ` that `Π(Σ)` reads besides its boundaries, as the clean-room oracle's state
description holds them (`test/oracle/pi-sigma.ts`, `PiState`): the base observations in force, the
incompatibilities and structural collapses in force, the domains whose closure is in force (taken
as valid for the current `Dom(D)`, A14, A42), and the items of past transitions no longer in force,
such as retracted observations and withdrawn constraints (A23, A38); and the recorded theorems of
item 14's Theorem row as the kernel holds them (`src/engine.ts`, `RecordedTheorem`), and the
values of its stage-indexed reflections, both of which the oracle does not model (A15).
-/

namespace ULFormal.Pi

/-- A base observation `Observe±(B, A, w)` in `G±`; its witness plays no part in `Π(Σ)`. `id` is
the kernel's `baseId`, by which a recorded theorem names the observation: two observations of one
`(B, p, A)` differ by it, so retracting the one a theorem names disables the theorem even when the
same fact is observed otherwise (item 14, Theorem row). The Base rule does not read it. -/
structure Observation (N : Type) where
  b : N
  p : Pol
  item : Item N
  id : Nat
  deriving DecidableEq, Repr

/-- A ground `(B, p, A)` that a recorded theorem requires: a `Live` premise of its rule. -/
structure Ground (N : Type) where
  b : N
  p : Pol
  item : Item N
  deriving DecidableEq, Repr

/-- A recorded theorem (item 14, Theorem row; the kernel's `recordTheorem`): its conclusion
`(B, p, A)`, the base observations it names, the grounds it requires, and the covers
`(B', cells)` its derivation used. Its record premises are the records of the named observations
and its `Live` premises the grounds; it is in force while every named observation is in `G±` and
every named cover is witnessed. Lean does not model the proof checker that admits it (item 11):
the record is data of `Σ`, as an observation is. -/
structure RecordedTheorem (N : Type) where
  b : N
  p : Pol
  item : Item N
  bases : List (Observation N)
  grounds : List (Ground N)
  covers : List (N × List N)
  deriving Repr

/-- An incompatibility `A ⊥_B C` in `C_B`. -/
structure Incompatibility (N : Type) where
  b : N
  left : Item N
  right : Item N
  deriving Repr

/-- A structural collapse `B ⊓ [A] = ⊥_B` in `C_B`. -/
structure Collapse (N : Type) where
  b : N
  item : Item N
  deriving Repr

/-- An inquiry state `Σ` as `Π(Σ)` reads it. -/
structure State (N : Type) where
  alg : BoundaryAlgebra N
  observations : List (Observation N)
  incompatibilities : List (Incompatibility N)
  collapses : List (Collapse N)
  /-- The domains `D` with `CloseDomain(D)` in `C_B` (A14, A42). -/
  closed : List N
  /-- The items named by past transitions no longer in force (A23, A38). -/
  history : List (Item N)
  /-- The recorded theorems of item 14's Theorem row, in force or not. -/
  theorems : List (RecordedTheorem N) := []
  /-- The reflection values (item 14, Structural; core.md §1 item 3): a stage-indexed reflection
  `Refl_k@Σ_t(J)` on an earlier stage, valid at that stage, receives the polarity that `J` has
  there, and none when its authority there is `Undetermined`. The values are data of `Σ`, as the
  kernel computes them from its archived stages (`reflectionValues`); they track no item, and a
  value for an item outside `U(Σ, Q)` gives no rule. -/
  reflections : List (Pol × Item N) := []

variable {N : Type}

/-- The items a recorded theorem tracks (the kernel's `recordTheorem`): its item and the items of
the grounds it requires. A named observation's item is tracked as an observation's, or as a past
transition's once it is retracted. -/
def RecordedTheorem.items (t : RecordedTheorem N) : List (Item N) := t.item :: t.grounds.map (·.item)

/-- The items tracked by `Σ` (item 14, Universe): the item of every observation, both sides of
every incompatibility, `A` and `A → ⊥` of every collapse (A2), the items of past transitions
(A23, A38), `⊥` (A22), and the items of every recorded theorem. -/
def State.tracked (σ : State N) : List (Item N) :=
  σ.observations.map (·.item) ++
    σ.incompatibilities.flatMap (fun c => [c.left, c.right]) ++
    σ.collapses.flatMap (fun c => [c.item, .imp c.item .bot]) ++
    σ.history ++ [.bot] ++ σ.theorems.flatMap RecordedTheorem.items

end ULFormal.Pi
