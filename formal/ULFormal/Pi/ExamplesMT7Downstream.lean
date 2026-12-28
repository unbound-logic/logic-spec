import ULFormal.Pi.ExamplesMT7
import ULFormal.Pi.GateNoLoosening

/-!
# Examples for MT-7: an admitted refinement and a downstream state

Corollary (a) of MT-7 and the premises of `pi_mt7_non_erasure`, on the states of
`ULFormal.Pi.ExamplesMT7`: one more record admits the proxy that `lake` refuses, and after that
refinement and a later `Observe⁺` of the universal, the universal keeps its `−` record and is in
`Collision`. A module of its own, so that `lake build` checks it alongside the other examples.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

set_option maxHeartbeats 4000000 in
/-- Corollary (a): one more record admits the proxy. -/
theorem lake_admitted : m1m2Verdict lake' proxyReq = .admitted := by decide +kernel

theorem afterRefine_downstream : Reach lake' afterRefine :=
  .tail (.tail (.refl _) (.refine _ _ (m1m2_of_verdict lake_admitted))) (.observe _ _)

/-- (1) for `afterRefine`, from `pi_mt7_non_erasure`: the counterexample `-White(swan_402)` keeps
the universal refuted, for the empty query, since the later `Observe⁺` tracks the universal. -/
theorem nonvacuous_non_erasure :
    (wfsInterp (pi afterRefine [])).tru (.record 1 .neg proxyReq.universal.canon) ∧
      (statusOf (wfs (pi afterRefine [])) 1 proxyReq.universal.canon).refuted = true :=
  pi_mt7_non_erasure (o := ⟨1, .neg, subj 10 5, 0⟩) (w := 5) rfl rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rfl (List.mem_cons_self ..) (by decide) (.tail (.refl _) (.observe _ _)) (by decide)
    (by decide) (wfsInterp_isWFM _)

set_option maxHeartbeats 4000000 in
/-- In `afterRefine` the universal is in `Collision`, not `Excluded`. -/
theorem afterRefine_collision :
    statusOf (wfs (pi afterRefine [])) 1 proxyReq.universal.canon = .collision := by
  decide +kernel

/-! `lake'` meets what `noLoosening` asks of a state, for both query sets of M1. -/

theorem lake'_closed₀ : universeClosed lake' [] = true := by decide +kernel
theorem lake'_closedBind : universeClosed lake' (proxyReq.bindQuery lake'.alg) = true := by
  decide +kernel
theorem lake'_closedProbes : universeClosed lake' (proxyReq.probes lake'.alg) = true := by
  decide +kernel

/-- (2)–(5) for the admitted proxy, from `m1m2_sound`, whose premises `noLoosening` gives: the
conditions of `M1M2Conditions` hold. -/
theorem nonvacuous_m1m2_sound : M1M2Conditions lake' proxyReq :=
  m1m2_sound (noLoosening lake'_closed₀ lake'_closedBind rfl rfl)
    (noLoosening lake'_closed₀ lake'_closedProbes rfl rfl) (m1m2_of_verdict lake_admitted)

/-- `lake'` refined by the proxy, then the fabricated `-FoundInLake7(swan_101)` (position 3)
retracted and `+FoundInLake7(swan_101)`, `+TaggedOnTuesday(swan_101)` observed. -/
def owed : State Nat :=
  (((lake'.refine proxyReq).retract 3).observe ⟨1, .pos, subj 11 6, 5⟩).observe
    ⟨1, .pos, subj 12 6, 6⟩

theorem owed_downstream : Reach lake' owed :=
  .tail (.tail (.tail (.tail (.refl _) (.refine _ _ (m1m2_of_verdict lake_admitted)))
    (.retract _ _)) (.observe _ _)) (.observe _ _)

set_option maxHeartbeats 4000000 in
/-- In `owed` the refinement owes a revision on `swan_101`, the one handle it kept. -/
theorem owed_obligations : refinementObligations owed = [(proxyReq, 6)] := by decide +kernel

/-- (5) for `owed`, from `refinementObligations_iff`: the obligation on `swan_101` is a kept
handle for which a `Live` record of `-δ` on `Swan` is possible, with the query set of M1(iv). -/
theorem nonvacuous_refinement_obligation :
    proxyReq ∈ owed.refinements ∧ 6 ∈ owed.alg.handles proxyReq.dst ∧
      .live proxyReq.src .neg (proxyReq.inst 6) ∈
        possible (settlesOn owed proxyReq (gateItems owed proxyReq (proxyReq.bindQuery owed.alg)))
          (contestsOn owed proxyReq (gateItems owed proxyReq (proxyReq.bindQuery owed.alg))) := by
  have hmem : (proxyReq, 6) ∈ refinementObligations owed := by
    rw [owed_obligations]
    exact List.mem_singleton_self _
  cases hr : owed.keptOf proxyReq with
  | error e =>
    have h := (mem_refinementObligations.mp hmem).2
    unfold State.owed at h
    rw [hr] at h
    cases h
  | ok vs => exact (refinementObligations_iff hr).mp hmem

end ULFormal.Pi.Examples
