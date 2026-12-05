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
the universal refuted. -/
theorem nonvacuous_non_erasure :
    (wfsInterp (pi afterRefine [])).tru (.record 1 .neg proxyReq.universal.canon) ∧
      (statusOf (wfs (pi afterRefine [])) 1 proxyReq.universal.canon).refuted = true :=
  pi_mt7_non_erasure (o := ⟨1, .neg, subj 10 5, 0⟩) (w := 5) rfl rfl
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rfl (List.mem_cons_self ..) (by decide) (.tail (.refl _) (.observe _ _)) (by decide)
    (wfsInterp_isWFM _)

set_option maxHeartbeats 4000000 in
/-- In `afterRefine` the universal is in `Collision`, not `Excluded`. -/
theorem afterRefine_collision :
    statusOf (wfs (pi afterRefine [])) 1 proxyReq.universal.canon = .collision := by
  decide +kernel

end ULFormal.Pi.Examples
