import ULFormal.Pi.Rights
import ULFormal.Pi.ExamplesMT7Downstream

/-!
# Witnesses for MT-11: a run of the claimant's kinds and a `Retract`

The premises of `ULFormal.Pi.Rights` met on the swan inquiry of `ULFormal.Pi.ExamplesMT7`
(`nonvacuous_*`), and a `Retract` that MT-11 (a) needs to exclude.

* `lakeRun`, a run of the claimant's kinds from `lake'`: the admitted `RefineBoundary` of the proxy
  (`lake_admitted`), a recorded theorem `+∀(x : Swan) White(x)` with no grounds, and reflection
  values and links. It meets the premises of (0), (b) and (c) (`nonvacuous_mt11_step`, `nonvacuous_mt11_run`).
* A `CloseDomain` and a `CloseSlot` on `lake'` change the frame, so each step has a kind outside
  the claimant's (`nonvacuous_mt11_step_outside`, `nonvacuous_mt11_step_outside_slot`).
* `lakeRefinedRun`, the same run after the refinement. `lakeRefined` keeps the counterexample
  `-White(swan_402)`, so with `∀(x : Swan) White(x)` queried the run meets every premise of (a)
  (`nonvacuous_mt11`). Nothing in `lakeRefined` tracks the universal: a refinement tracks nothing.
* The control (`retract_control_mt11`): from `lakeRefined`, one `Retract` of the counterexample
  (position 0) is a run of `refine`, `recordTheorem` and `retract`, a set with a gating kind, and
  after it `decide` finds `rec(Swan, -, ∀(x : Swan) White(x))` no longer derived for the queried
  universal.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- A recorded theorem `+∀(x : Swan) White(x)` on `Swan`, with no bases, grounds or covers. The
Lean model's `recordTheorem` takes any theorem (MT-11 Scope). -/
def whiteThm : RecordedTheorem Nat := ⟨1, .pos, allWhite, [], [], [], []⟩

/-- `lake'` refined by the proxy. -/
def lakeRefined : State Nat := lake'.refine proxyReq

/-- `lakeRefined` with `whiteThm` recorded. -/
def lakeRecorded : State Nat := { lakeRefined with theorems := lakeRefined.theorems ++ [whiteThm] }

/-- `lakeRecorded` with the reflection values and links set to none. -/
def lakeReflected : State Nat := { lakeRecorded with reflections := [], reflectionLinks := [] }

/-- The admitted refinement, labelled `refine`. -/
theorem lake_refine_step : StepK (some .refine) lake' lakeRefined :=
  .refine _ _ (m1m2_of_verdict lake_admitted)

/-- A run of the claimant's kinds from `lake'`: `refine`, `recordTheorem`, `reflect`. -/
theorem lakeRun : ReachBy Claimant lake' lakeReflected :=
  .tail (.tail (.tail (.refl lake') lake_refine_step trivial)
    (.recordTheorem lakeRefined whiteThm) trivial) (.reflect lakeRecorded [] [] lakeRecorded.gate) trivial

/-- The run of `lakeRun` after its refinement: `recordTheorem`, `reflect`. -/
theorem lakeRefinedRun : ReachBy Claimant lakeRefined lakeReflected :=
  .tail (.tail (.refl lakeRefined) (.recordTheorem lakeRefined whiteThm) trivial)
    (.reflect lakeRecorded [] [] lakeRecorded.gate) trivial

/-- (0) on the refinement step of `lakeRun`. -/
theorem nonvacuous_mt11_step :
    KeepsFrame lake' lakeRefined ∧ (∀ o ∈ lake'.observations, o ∈ lakeRefined.observations) ∧
      (some Kind.refine ≠ some Kind.observe → lakeRefined.observations = lake'.observations) :=
  pi_mt11_step pi_mt11_claimant lake_refine_step trivial

/-- `pi_mt11_step_outside` with its premise met: closing `Swan` in `lake'` changes the closed
domains, so the step, a `close`, has a kind outside the claimant's. -/
theorem nonvacuous_mt11_step_outside :
    ¬ KeepsFrame lake' { lake' with closed := lake'.closed ++ [1] } ∧
      ∃ k', some Kind.close = some k' ∧ ¬ Claimant k' :=
  have hch : ¬ KeepsFrame lake' { lake' with closed := lake'.closed ++ [1] } :=
    fun h => List.cons_ne_nil 1 [] h.closed
  ⟨hch, pi_mt11_step_outside pi_mt11_claimant (.close lake' 1) hch⟩

/-- `pi_mt11_step_outside` with its premise met by a slot closure: closing the slot of
`∀(x : Swan) White(x)` in `lake'` changes the slot closures, so the step, a `closeSlot`, has a kind
outside the claimant's. -/
theorem nonvacuous_mt11_step_outside_slot :
    ¬ KeepsFrame lake' { lake' with slotClosed := lake'.slotClosed ++ [(1, allWhite)] } ∧
      ∃ k', some Kind.closeSlot = some k' ∧ ¬ Claimant k' :=
  have hch : ¬ KeepsFrame lake' { lake' with slotClosed := lake'.slotClosed ++ [(1, allWhite)] } :=
    fun h => List.cons_ne_nil (1, allWhite) [] h.slotClosed
  ⟨hch, pi_mt11_step_outside pi_mt11_claimant (.closeSlot lake' 1 allWhite) hch⟩

/-- (b) and (c) on `lakeRun`: the frame and the observations of `lake'`, the rules of
`∀(x : Swan) White(x)` without the enumeration instance (`lake'` closes `Swan` neither whole nor by
a slot closure), and the minimal witnessed covers of `lake'`. -/
theorem nonvacuous_mt11_run :
    KeepsFrame lake' lakeReflected ∧ lakeReflected.observations = lake'.observations ∧
      shapeInsts lakeReflected [] (.quant .all 1 (subjX 10)) =
        lake'.alg.bounds.flatMap (fun b =>
          quantInsts b (.quant .all 1 (subjX 10)) .all false
            ((lake'.alg.handles 1).map fun h => (((subjX 10).open h).canon, none))) ∧
      ∀ b, lakeReflected.alg.minimalCovers b = lake'.alg.minimalCovers b :=
  ⟨pi_mt11_b pi_mt11_claimant lakeRun,
    pi_mt11_c pi_mt11_claimant pi_mt11_claimant_no_observe lakeRun,
    pi_mt11_b_enumeration (d := 1) pi_mt11_claimant lakeRun (fun h => List.not_mem_nil h)
      (fun _ h _ => List.not_mem_nil h) [] .all (subjX 10),
    (pi_mt11_b_covers pi_mt11_claimant lakeRun).2.2.1⟩

/-- (a) on `lakeRefinedRun`: the counterexample `-White(swan_402)` on `Swan` refutes
`∀(x : Swan) White(x)`, so its `-` record is true in the well-founded model of `Π(lakeReflected)`
for the query that holds it. -/
theorem nonvacuous_mt11 :
    (wfsInterp (pi lakeReflected [allWhite])).tru (.record 1 .neg allWhite.canon) :=
  pi_mt11_a (o := ⟨1, .neg, subj 10 5, 0⟩) (w := 5) pi_mt11_claimant lakeRefinedRun
    [allWhite] (List.mem_append_left _ (List.mem_singleton_self _)) (by decide) rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rfl (List.mem_cons_self ..) (by decide) (wfsInterp_isWFM _)

/-- `lakeRefined` with the counterexample `-White(swan_402)` (position 0) retracted. -/
def lakeRetracted : State Nat := lakeRefined.retract 0

/-- The claimant's kinds and `retract`. -/
def ClaimantOrRetract : Kind → Prop
  | .refine => True
  | .recordTheorem => True
  | .retract => True
  | _ => False

set_option maxHeartbeats 4000000 in
/-- After the `Retract`, `rec(Swan, -, ∀(x : Swan) White(x))` is not derived for the queried
universal. -/
theorem lakeRetracted_no_record :
    PiAtom.record 1 .neg allWhite.canon ∉ (wfs (pi lakeRetracted [allWhite])).1 := by
  decide +kernel

/-- **The control.** A run of `ClaimantOrRetract` from `lakeRefined`, whose one step retracts the
counterexample, ends where the `-` record that (a) keeps for the queried universal is gone: the set
holds `retract`, and without `NoGating` the conclusion of (a) fails. -/
theorem retract_control_mt11 :
    ReachBy ClaimantOrRetract lakeRefined lakeRetracted ∧ ¬ NoGating ClaimantOrRetract ∧
      ¬ (wfsInterp (pi lakeRetracted [allWhite])).tru (.record 1 .neg allWhite.canon) :=
  ⟨.tail (.refl lakeRefined) (.retract lakeRefined 0) trivial, fun h => h.1 trivial,
    lakeRetracted_no_record⟩

end ULFormal.Pi.Examples
