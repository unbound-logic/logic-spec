import ULFormal.Pi.Boundary

/-!
# An inquiry state `Σ`

The parts of `Σ` that `Π(Σ)` reads besides its boundaries, as the clean-room oracle's state
description holds them (`test/oracle/pi-sigma.ts`, `PiState`): the base observations in force, the
incompatibilities and structural collapses in force, the domains whose closure is in force (taken
as valid for the current `Dom(D)`, A14, A42), and the items of past transitions no longer in force,
such as retracted observations and withdrawn constraints (A23, A38). Recorded theorems and
reflection values are not modeled (A15).
-/

namespace ULFormal.Pi

/-- A base observation `Observe±(B, A, w)` in `G±`; its witness plays no part in `Π(Σ)`. -/
structure Observation (N : Type) where
  b : N
  p : Pol
  item : Item N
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

variable {N : Type}

/-- The items tracked by `Σ` (item 14, Universe): the item of every observation, both sides of
every incompatibility, `A` and `A → ⊥` of every collapse (A2), the items of past transitions
(A23, A38), and `⊥` (A22). -/
def State.tracked (σ : State N) : List (Item N) :=
  σ.observations.map (·.item) ++
    σ.incompatibilities.flatMap (fun c => [c.left, c.right]) ++
    σ.collapses.flatMap (fun c => [c.item, .imp c.item .bot]) ++
    σ.history ++ [.bot]

end ULFormal.Pi
