import ULFormal.Pi.ExamplesMT10

/-!
# Examples for MT-10 (3): admitted first, refused after, by a `Declare` and a `Withdraw`

Both examples read the swan inquiry under `structAlg`, which judges no handle contingent, so that
M1(iii) does not run at admission. Each records a request admitted there, then an admitted step that
the check does not read at admission; the standing verdict is then a refusal
(`pi_mt10_order_admitted_refused`).

* A `Declare` of `swanAlg`, which judges `swan_402` and `swan_101` contingent, with the data of the gate
  that the stage it starts gives: the extensional excision `excisionReq` now names a contingent handle
  (`nonvacuous_contingent_declare_after`).
* A `Withdraw` of the collapse that alone makes `-δ(swan_402)` live: the proxy no longer binds the
  handle it excises (`nonvacuous_collapse_withdrawn_after`).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- `swanAlg` judging no handle contingent. -/
def structAlg : BoundaryAlgebra Nat := { swanAlg with contingent := fun _ _ => false }

/-- `swanAlg` grows `structAlg`: a `Declare` of `swanAlg` is an admitted step. -/
theorem structAlg_grows : structAlg.Grows swanAlg :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- The records of `lake` under `structAlg`. -/
def structLake : State Nat :=
  mkState structAlg [⟨1, .neg, subj 10 5, 0⟩, ⟨1, .pos, subj 11 5, 1⟩, ⟨1, .pos, subj 12 5, 2⟩]
    [] []

set_option maxHeartbeats 4000000 in
/-- Under `structAlg`, the extensional excision of `swan_402` is admitted. -/
theorem structLake_admitted : m1m2Verdict structLake excisionReq = .admitted := by
  decide +kernel

/-- The data of the gate over `swanAlg`, where no boundary is left out and no reflection has a value. -/
def swanGate : Refinement Nat → Gate Nat := fun _ => ⟨swanAlg, swanAlg, [], [], [], [], []⟩

/-- The `Declare` of `swanAlg`, and the data of the stage it starts. -/
def swanDeclared : List (Label Nat) := [.declare swanAlg, .reflect [] [] swanGate]

set_option maxHeartbeats 4000000 in
/-- Once `swanAlg` is declared, the excision names a contingent handle. -/
theorem contingent_declared_refused :
    m1m2Verdict (Label.run swanDeclared structLake) excisionReq = .contingentExcision := by
  decide +kernel

/-- (3), admitted first and refused after: the excision, then the `Declare` that makes the
excised handle contingent. Every step is admitted. -/
theorem nonvacuous_contingent_declare_after :
    Reach structLake (Label.run (.refine excisionReq :: swanDeclared) structLake) ∧
      ∃ c, standingRefusal (Label.run (.refine excisionReq :: swanDeclared) structLake)
          excisionReq = some c ∧ c.verdict = .contingentExcision := by
  have hn : structLake.NoCopy excisionReq := by
    intro _ h
    have he : structLake.refinements = [] := rfl
    rw [he] at h
    cases h
  obtain ⟨c, hc, hv⟩ := m1m2Refusal_of_verdict contingent_declared_refused (by decide)
  have he : Label.eraseRequest excisionReq (.refine excisionReq :: swanDeclared) = swanDeclared := by
    have hk : (Label.refine excisionReq).keeps excisionReq = false := by decide
    rw [Label.eraseRequest, List.filter_cons_of_neg (by rw [hk]; decide)]
    rfl
  exact ⟨Label.reach_run ⟨m1m2_of_verdict structLake_admitted, structAlg_grows, trivial, trivial⟩, c,
    by rw [pi_mt10_run hn, he, hc], hv⟩

/-- `-White(swan_402)` on `Swan`, with the collapse `Swan ⊓ [~(FoundInLake7 ∧ TaggedOnTuesday)
(swan_402)] = ⊥`, which makes `-δ(swan_402)` live for the proxy. -/
def collapsedLake : State Nat :=
  { mkState structAlg [⟨1, .neg, subj 10 5, 0⟩] [] [] with
    collapses := [⟨1, .flip (.and (subj 11 5) (subj 12 5))⟩] }

set_option maxHeartbeats 4000000 in
/-- With the collapse in force, the proxy is admitted. -/
theorem collapsed_admitted : m1m2Verdict collapsedLake proxyReq = .admitted := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- With the collapse withdrawn, the proxy no longer binds `swan_402`. -/
theorem collapse_withdrawn_refused :
    m1m2Verdict ((Label.withdraw (.collapse 0)).apply collapsedLake) proxyReq =
      .unboundCriterion := by
  decide +kernel

/-- (3), admitted first and refused after: the proxy, then the `Withdraw` of the collapse. -/
theorem nonvacuous_collapse_withdrawn_after :
    Reach collapsedLake (Label.run [.refine proxyReq, .withdraw (.collapse 0)] collapsedLake) ∧
      ∃ c, standingRefusal ((Label.withdraw (.collapse 0)).apply (collapsedLake.refine proxyReq))
          proxyReq = some c ∧ c.verdict = .unboundCriterion := by
  have hn : collapsedLake.NoCopy proxyReq := by
    intro _ h
    have he : collapsedLake.refinements = [] := rfl
    rw [he] at h
    cases h
  obtain ⟨c, hc, hv⟩ := m1m2Refusal_of_verdict collapse_withdrawn_refused (by decide)
  exact ⟨Label.reach_run ⟨m1m2_of_verdict collapsed_admitted, trivial, trivial⟩, c,
    (pi_mt10_order_admitted_refused (t := .withdraw (.collapse 0)) hn rfl hc).2, hv⟩

end ULFormal.Pi.Examples
