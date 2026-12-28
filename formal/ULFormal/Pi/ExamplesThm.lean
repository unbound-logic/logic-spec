import ULFormal.Pi.ExamplesMT9b
import ULFormal.Pi.MT8b

/-!
# Examples for recorded theorems in `Π(Σ)`

Small inquiry states with a recorded theorem, evaluated by `decide` as in `ULFormal.Pi.Examples`.
`⊤_B` (`0`) is covered by the disjoint cells `1` and `2` (`coveredPair`), and the cover is judged
witnessed (`thmAlg`). `+P` is observed on `1` with id `10` and on `2` with id `11`. The recorded
theorem `crossThm` concludes `+P` on `1` from a derivation that grounds `+P` on both cells by those
observations, glues them over `{1, 2} ▷ ⊤_B` and weakens the result onto `1`: it names both
observations and the cover.

* `crossing_premise`, `crossing_covers`: the rule of `crossThm` has its head on `1` and a premise on
  the disjoint `2`, so the one-step reading of MT-4 (1) for every rule of `Π(Σ)` fails, and the
  theorem names a witnessed cover crossing `2`, the exception of `pi_mt4_no_premise_on_disjoint`.
  The state is valid: the theorem is chained, and `evalPi` accepts it (`crossState_checked`).
* `crossState_thmLive`: the record `crossThm` supplies is `Live` (MT-8b's `ThmLive`).
* `nonvacuous_live_only_while_retract`: after `Retract` of the observation with id `11` and a new
  observation of the same fact `+P` on `2` with id `12`, the fact is `Live` on `2` but the theorem is
  out of force: it names the observation, not the fact. The record of `+P` on `1` stays `Live` by
  its own Base rule (MT-8b, Scope).
* `nonvacuous_live_only_while_withdraw`: after `Withdraw` of the cover, the theorem is out of force.
* `nonvacuous_order_independent`: the observations in the other order give the same answer.
* `nonvacuous_reflection_value`: a reflection value `+` (`State.reflections`) makes the record of its
  item `Live` on every boundary of `𝔅(Σ)`, and `Retract` keeps the value.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

/-- `coveredPair` with the cover `{1, 2} ▷ ⊤_B` judged witnessed, in either order of its cells. -/
def thmAlg : BoundaryAlgebra Nat :=
  { coveredPair with
    witnessed := fun b cells => b == 0 && (cells == [1, 2] || cells == [2, 1]) }

/-- `+P` on cell `1`, with id `10`. -/
def obsEven : Observation Nat := ⟨1, .pos, P, 10⟩

/-- `+P` on cell `2`, with id `11`. -/
def obsOdd : Observation Nat := ⟨2, .pos, P, 11⟩

/-- `+P` on `1`, recorded from the derivation that grounds `+P` on `1` and `2` by `obsEven` and
`obsOdd`, glues them over `{1, 2} ▷ ⊤_B` and weakens the result onto `1`. -/
def crossThm : RecordedTheorem Nat :=
  ⟨1, .pos, P, [obsEven, obsOdd], [], [(0, [1, 2])], []⟩

/-- `obsEven`, `obsOdd` and `crossThm`. -/
def crossState : State Nat :=
  { mkState thmAlg [obsEven, obsOdd] [] [] with theorems := [crossThm] }

theorem crossState_checked : (evalPi crossState []).isOk = true := by decide

theorem crossThm_mem : crossThm ∈ crossState.theorems := List.mem_singleton_self _

/-- **The rule of `crossThm` crosses disjoint boundaries.** Its head lies on `1` and one of its
premises on `2`, and `1 ⊓ 2 = ⊥_B`: MT-4 (1) read for every rule of `Π(Σ)` fails, as it does for the
kernel. -/
theorem crossing_premise :
    crossState.alg.meet 1 2 = .disjoint ∧
      ∃ r ∈ pi crossState [], crossState.alg.refines r.head.bnd 1 = true ∧ ∃ y ∈ r.pos, y.bnd = 2 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨r, hr, hh⟩ := List.any_eq_true.mp
    (show (pi crossState []).any (fun r => crossState.alg.refines r.head.bnd 1 &&
        r.pos.any fun y => y.bnd == 2) = true by decide)
  rw [Bool.and_eq_true] at hh
  obtain ⟨y, hy, hyb⟩ := List.any_eq_true.mp hh.2
  exact ⟨r, hr, hh.1, y, hy, Nat.eq_of_beq_eq_true hyb⟩

/-- **`crossThm` names a witnessed cover crossing `2`**: the cover of `⊤_B`, which is not at or below
`2`, has the cell `2`. -/
theorem crossing_covers : ¬ crossState.ThmCoversBelow 2 := by
  intro h
  have h' := h crossThm crossThm_mem (by decide) (0, [1, 2]) (List.mem_singleton_self _)
    (memB_iff.mp (show memB 0 crossState.alg.bounds = true by decide)) 2
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
  revert h'
  decide

/-- **The record `crossThm` supplies is `Live`.** -/
theorem crossState_thmLive {M : Interp (PiAtom Nat)} (hM : IsWFM (pi crossState []) M) :
    ThmLive crossState (pi crossState []) M crossThm := by
  have hprem : ∀ pr ∈ crossThm.prems, wfsValue (pi crossState []) pr.liveAtom = .tt := by decide
  have hlow : ∀ pr ∈ crossThm.prems, memB pr.a (univ crossState []) = true := by decide
  have hr : crossThm.inst.liveRule crossThm.prems ∈ pi crossState [] :=
    pi_thm_liveRule_mem crossThm_mem (by decide) (memB_iff.mp (by decide)) (memB_iff.mp (by decide))
      (by decide) fun _ pr hpr => memB_iff.mp (hlow pr hpr)
  refine ⟨by decide, hr, fun pr hpr => (hM.of_wfsValue _).1 (hprem pr hpr),
    (hM.of_wfsValue _).2.1 (by decide)⟩

/-- **Non-vacuity of `pi_mt8b_supplies`.** -/
theorem nonvacuous_supplies {M : Interp (PiAtom Nat)} (hM : IsWFM (pi crossState []) M) :
    M.tru (.live 1 .pos P) :=
  pi_mt8b_supplies hM (crossState_thmLive hM)

/-- `Retract` of `obsOdd`, then `+P` on `2` observed again with id `12`. -/
def retracted : State Nat := (crossState.retract 1).observe ⟨2, .pos, P, 12⟩

theorem retracted_checked : (evalPi retracted []).isOk = true := by decide

/-- **Non-vacuity of `pi_mt8b_live_only_while`, retraction.** The fact `+P` on `2` is `Live` again,
by the new observation, but `crossThm` names the retracted one and is out of force, so the record it
supplies is not `Live`; `+P` on `1` stays `Live` by its own Base rule. -/
theorem nonvacuous_live_only_while_retract {M : Interp (PiAtom Nat)}
    (hM : IsWFM (pi retracted []) M) :
    M.tru (.live 2 .pos P) ∧ M.tru (.live 1 .pos P) ∧ obsOdd ∉ retracted.observations ∧
      ¬ ThmLive retracted (pi retracted []) M crossThm := by
  refine ⟨(hM.of_wfsValue _).1 (by decide), (hM.of_wfsValue _).1 (by decide), fun h => ?_,
    fun h => ?_⟩
  · have h' := memB_iff.mpr h
    revert h'
    decide
  · have h' := memB_iff.mpr ((pi_mt8b_live_only_while h).1 obsOdd
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    revert h'
    decide

/-- `Withdraw` of the cover `{1, 2} ▷ ⊤_B`: no cover stays witnessed. -/
def withdrawn : State Nat := crossState.withdraw (.covers fun _ _ => false)

theorem withdrawn_checked : (evalPi withdrawn []).isOk = true := by decide

/-- **Non-vacuity of `pi_mt8b_live_only_while`, withdrawal.** The cover `crossThm` names is no
longer witnessed, so the record it supplies is not `Live`. -/
theorem nonvacuous_live_only_while_withdraw {M : Interp (PiAtom Nat)} :
    ¬ ThmLive withdrawn (pi withdrawn []) M crossThm := fun h => by
  have h' := (pi_mt8b_live_only_while h).2.1 (0, [1, 2]) (List.mem_singleton_self _)
  revert h'
  decide

/-- The observations of `crossState` in the other order. -/
def reordered : State Nat := crossState.withObs [obsOdd, obsEven] crossState.history

theorem reordered_sameMem : SameMem [obsOdd, obsEven] crossState.observations := fun a => by
  show a ∈ [obsOdd, obsEven] ↔ a ∈ [obsEven, obsOdd]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact Or.comm

/-- **Non-vacuity of `pi_mt8b_order_independent`.** -/
theorem nonvacuous_order_independent {M M' : Interp (PiAtom Nat)}
    (hM : IsWFM (pi crossState []) M) (hM' : IsWFM (pi reordered []) M') :
    ThmLive reordered (pi reordered []) M' crossThm :=
  (pi_mt8b_order_independent reordered_sameMem (SameMem.refl _) hM hM' crossThm).mpr
    (crossState_thmLive hM)

/-! ## A reflection value -/

/-- `Refl_0@Σ_0(1 ⊩+ P)`: the reflection of `+P` on `1` at stage `0`. -/
def reflP : Item Nat := .refl 0 (some 0) 1 (.pol .pos) P

/-- `crossState` with `reflP` tracked as a past item and given the value `+`. -/
def reflState : State Nat := { crossState with history := [reflP], reflections := [(.pos, reflP)] }

theorem reflState_checked : (evalPi reflState []).isOk = true := by decide

/-- **Non-vacuity of the reflection values.** The value `+` of `reflP` makes its record `Live` on
every boundary of `𝔅(Σ)`, from no premise (`FactSource.refl`), and `Retract` keeps it: a transition
gives every reflection the same value, as MT-6 reads it. -/
theorem nonvacuous_reflection_value {M : Interp (PiAtom Nat)} (hM : IsWFM (pi reflState []) M) :
    (∀ b ∈ reflState.alg.bounds, M.tru (.live b .pos reflP.canon)) ∧
      (reflState.retract 0).reflections = reflState.reflections := by
  have h : ∀ b ∈ reflState.alg.bounds, wfsValue (pi reflState []) (.live b .pos reflP.canon) = .tt := by
    decide
  exact ⟨fun b hb => (hM.of_wfsValue _).1 (h b hb), rfl⟩

end ULFormal.Pi.Examples
