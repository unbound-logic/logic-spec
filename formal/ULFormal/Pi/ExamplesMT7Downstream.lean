import ULFormal.Pi.ExamplesMT7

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

/-- (2)–(5) for the admitted proxy, from `m1m2_sound`: every condition the check reads holds. -/
theorem nonvacuous_m1m2_sound : M1M2Conditions lake' proxyReq :=
  m1m2_sound (m1m2_of_verdict lake_admitted)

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
handle whose `δ` is `Live -` on `Swan`, with the query set of M1(iv). -/
theorem nonvacuous_refinement_obligation :
    proxyReq ∈ owed.refinements ∧ 6 ∈ owed.alg.handles proxyReq.dst ∧
      (wfsInterp (pi owed (proxyReq.bindQuery owed.alg))).tru
        (.live proxyReq.src .neg (proxyReq.inst 6)) := by
  have hmem : (proxyReq, 6) ∈ refinementObligations owed := by
    rw [owed_obligations]
    exact List.mem_singleton_self _
  cases hP : evalPi owed (proxyReq.bindQuery owed.alg) with
  | error e =>
    have hr : owed.refinements = [proxyReq] := rfl
    simp [refinementObligations, hr, hP] at hmem
  | ok P =>
    obtain rfl := evalPi_ok hP
    exact (refinementObligations_iff hP (wfsInterp_isWFM _)).mp hmem

end ULFormal.Pi.Examples
