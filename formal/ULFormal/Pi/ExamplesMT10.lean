import ULFormal.Pi.MT10
import ULFormal.Pi.ExamplesMT7Downstream

/-!
# Examples for MT-10: standing verdicts on the swan inquiry

The premises of the theorems of `ULFormal.Pi.MT10` met on the states of
`ULFormal.Pi.ExamplesMT7`, where `lake'` admits the proxy that `lake` refuses (`lake_admitted`,
`lake_refused`).

* **(1) and (4).** The proxy admitted on `lake'` stands right after its admission, and so meets
  the conditions of `M1M2Conditions` on `lake'` (`nonvacuous_standing_at_admission`,
  `nonvacuous_standing_sound`).
* **(2).** The standing verdict after the refinement and a `Retract` is the verdict of the proxy on
  the `Retract` alone (`nonvacuous_run`).
* **(3), admitted in both orders.** `+TaggedOnTuesday(swan_101)` observed before or after the
  proxy: both runs are admitted steps and end in the same state (`nonvacuous_order_admitted`),
  as (5) gives for the two runs (`nonvacuous_permute`).
* **(3), refused first and admitted after.** The proxy refused on `lake` and admitted once
  `-FoundInLake7(swan_101)` is observed: the two orders differ by the record alone
  (`nonvacuous_order_refused_admitted`).
* **Provenance.** The revision obligation of `owed` on `swan_101` appears in the provenance of the
  proxy's slot (`nonvacuous_obligation_in_provenance`).

The transitions that a refinement admitted first and refused after leaves standing are in
`ULFormal.Pi.ExamplesMT10Lake` and `ULFormal.Pi.ExamplesMT10Kinds`.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- `lake'` records no refinement. -/
theorem lake'_noCopy (r : Refinement Nat) : lake'.NoCopy r := by
  intro _ h
  have he : lake'.refinements = [] := rfl
  rw [he] at h
  cases h

/-- L2 and (1): the proxy stands right after its admission on `lake'`. -/
theorem nonvacuous_standing_at_admission : standingRefusal (lake'.refine proxyReq) proxyReq = none :=
  pi_mt10_admission (lake'_noCopy _) (m1m2_of_verdict lake_admitted)

/-- (4): a standing verdict of none, so the conditions of M1 and M2 on the state with the proxy
erased. `noLoosening` gives the premises: a refinement changes nothing that it asks of a state. -/
theorem nonvacuous_standing_sound :
    M1M2Conditions ((lake'.refine proxyReq).unrefine proxyReq) proxyReq :=
  pi_mt10_standing_sound (σ := lake'.refine proxyReq)
    (noLoosening lake'_closed₀ lake'_closedBind rfl rfl)
    (noLoosening lake'_closed₀ lake'_closedProbes rfl rfl) nonvacuous_standing_at_admission

/-- (2): the proxy, then the `Retract` of `-FoundInLake7(swan_101)` (position 3). -/
theorem nonvacuous_run :
    standingRefusal (Label.run [.refine proxyReq, .retract 3] lake') proxyReq =
      m1m2Refusal (Label.run (Label.eraseRequest proxyReq [.refine proxyReq, .retract 3]) lake')
        proxyReq :=
  pi_mt10_run (lake'_noCopy _) _

/-- `+TaggedOnTuesday(swan_101)` on `Swan`. -/
def taggedObs : Observation Nat := ⟨1, .pos, subj 12 6, 4⟩

set_option maxHeartbeats 4000000 in
/-- The proxy is admitted after `+TaggedOnTuesday(swan_101)` as well. -/
theorem tagged_admitted : m1m2Verdict ((Label.observe taggedObs).apply lake') proxyReq = .admitted := by
  decide +kernel

/-- (3), admitted in both orders: both runs are admitted steps, and they end in the same state. -/
theorem nonvacuous_order_admitted :
    Reach lake' (Label.run [.refine proxyReq, .observe taggedObs] lake') ∧
      Reach lake' (Label.run [.observe taggedObs, .refine proxyReq] lake') ∧
      (Label.observe taggedObs).apply (lake'.refine proxyReq) =
        ((Label.observe taggedObs).apply lake').refine proxyReq :=
  ⟨Label.reach_run ⟨m1m2_of_verdict lake_admitted, trivial, trivial⟩,
    Label.reach_run ⟨trivial, m1m2_of_verdict tagged_admitted, trivial⟩,
    pi_mt10_order_admitted (t := .observe taggedObs) rfl lake' proxyReq⟩

/-- (5): the two runs of `nonvacuous_order_admitted` differ only in where the proxy sits. -/
theorem nonvacuous_permute :
    Label.run [.refine proxyReq, .observe taggedObs] lake' =
      Label.run [.observe taggedObs, .refine proxyReq] lake' :=
  pi_mt10_permute rfl rfl lake'

/-- `-FoundInLake7(swan_101)` on `Swan`, the record that turns `lake` into `lake'`. -/
def fabricatedObs : Observation Nat := ⟨1, .neg, subj 11 6, 3⟩

/-- (3), refused first and admitted after: the proxy is refused on `lake` and admitted once
`-FoundInLake7(swan_101)` is observed; the state with the observation first is the state with the
proxy first and its record added, and the two track the same items. -/
theorem nonvacuous_order_refused_admitted :
    m1m2 lake proxyReq = false ∧
      Reach lake (Label.run [.observe fabricatedObs, .refine proxyReq] lake) ∧
      (((Label.observe fabricatedObs).apply lake).refine proxyReq).unrefine proxyReq =
        (Label.observe fabricatedObs).apply lake ∧
      (((Label.observe fabricatedObs).apply lake).refine proxyReq).tracked =
        ((Label.observe fabricatedObs).apply lake).tracked := by
  obtain ⟨c, hc, _⟩ := m1m2Refusal_of_verdict lake_refused (by decide)
  have hn : lake.NoCopy proxyReq := by
    intro _ h
    have he : lake.refinements = [] := rfl
    rw [he] at h
    cases h
  refine ⟨?_, Label.reach_run ⟨trivial, m1m2_of_verdict lake_admitted, trivial⟩,
    pi_mt10_order_refused_admitted (t := .observe fabricatedObs) hn rfl⟩
  unfold m1m2
  rw [hc]
  rfl

/-- Provenance: the revision obligation of `owed` on `swan_101` appears in the provenance of the
proxy's slot. -/
theorem nonvacuous_obligation_in_provenance :
    ∃ vs, (proxyReq, standingRefusal owed proxyReq, vs) ∈
      narrowingProvenance owed proxyReq.provSlot.1 proxyReq.provSlot.2 ∧ 6 ∈ vs :=
  obligation_in_provenance (by rw [owed_obligations]; exact List.mem_singleton_self _)

end ULFormal.Pi.Examples
