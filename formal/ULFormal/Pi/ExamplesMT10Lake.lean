import ULFormal.Pi.ExamplesMT10

/-!
# Examples for MT-10 (3): admitted first, refused after, on the swan inquiry

The proxy `proxyReq` is admitted on `lake'` (`lake_admitted`). Each theorem below records it first
and then one transition that the check does not read at admission; the standing verdict of the
proxy is then a refusal, and it is the refusal of the proxy on the transition alone
(`pi_mt10_order_admitted_refused`).

* `Retract` of `-FoundInLake7(swan_101)`, the ground of the witness: unwitnessed
  (`nonvacuous_witness_ground_retracted_after`).
* `Retract` of `-White(swan_402)`, the counterexample: not refuted
  (`nonvacuous_counterexample_retracted_after`).
* `Observe⁺(Swan, ¬FoundInLake7(swan_101) → White(swan_101))`, a conditional that links the
  criterion to the target: circular (`nonvacuous_alias_observed_after`).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

set_option maxHeartbeats 4000000 in
/-- With its ground retracted, the proxy has no witness. -/
theorem ground_retracted_refused :
    m1m2Verdict ((Label.retract 3).apply lake') proxyReq = .unwitnessedProxy := by
  decide +kernel

/-- (3), admitted first and refused after: the proxy, then the `Retract` of its witness's ground. -/
theorem nonvacuous_witness_ground_retracted_after :
    m1m2 lake' proxyReq = true ∧
      ∃ c, standingRefusal ((Label.retract 3).apply (lake'.refine proxyReq)) proxyReq = some c ∧
        c.verdict = .unwitnessedProxy :=
  let ⟨c, hc, hv⟩ := m1m2Refusal_of_verdict ground_retracted_refused (by decide)
  ⟨m1m2_of_verdict lake_admitted, c,
    (pi_mt10_order_admitted_refused (t := .retract 3) (lake'_noCopy _) rfl hc).2, hv⟩

set_option maxHeartbeats 4000000 in
/-- With its counterexample retracted, the target is not refuted. -/
theorem counterexample_retracted_refused :
    m1m2Verdict ((Label.retract 0).apply lake') proxyReq = .notRefuted := by
  decide +kernel

/-- (3), admitted first and refused after: the proxy, then the `Retract` of `-White(swan_402)`. -/
theorem nonvacuous_counterexample_retracted_after :
    m1m2 lake' proxyReq = true ∧
      ∃ c, standingRefusal ((Label.retract 0).apply (lake'.refine proxyReq)) proxyReq = some c ∧
        c.verdict = .notRefuted :=
  let ⟨c, hc, hv⟩ := m1m2Refusal_of_verdict counterexample_retracted_refused (by decide)
  ⟨m1m2_of_verdict lake_admitted, c,
    (pi_mt10_order_admitted_refused (t := .retract 0) (lake'_noCopy _) rfl hc).2, hv⟩

/-- `Observe⁺(Swan, ¬FoundInLake7(swan_101) → White(swan_101))`. -/
def aliasObs : Observation Nat := ⟨1, .pos, .imp (.flip (subj 11 6)) (subj 10 6), 4⟩

set_option maxHeartbeats 4000000 in
/-- With the conditional observed, the criterion links to the target. -/
theorem alias_observed_refused :
    m1m2Verdict ((Label.observe aliasObs).apply lake') proxyReq = .circular := by
  decide +kernel

/-- (3), admitted first and refused after: the proxy, then the conditional. -/
theorem nonvacuous_alias_observed_after :
    m1m2 lake' proxyReq = true ∧
      ∃ c, standingRefusal ((Label.observe aliasObs).apply (lake'.refine proxyReq)) proxyReq =
          some c ∧ c.verdict = .circular :=
  let ⟨c, hc, hv⟩ := m1m2Refusal_of_verdict alias_observed_refused (by decide)
  ⟨m1m2_of_verdict lake_admitted, c,
    (pi_mt10_order_admitted_refused (t := .observe aliasObs) (lake'_noCopy _) rfl hc).2, hv⟩

end ULFormal.Pi.Examples
