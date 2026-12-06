import ULFormal.Pi.ExamplesMT34
import ULFormal.Pi.Cover

/-!
# MT-4 (3) needs the observed items in `U(Σ₀, ∅)`

`pi_mt4_selective_survival_closed` asks that the items of the added observations already belong
to `U(Σ₀, ∅)` (`hitems`). This module shows that the premise cannot be weakened to `U(Σ₀, Q)`: a
state that meets every other premise, every law that `pieval` checks, and that `evalPi` accepts,
where a query-level answer derived from rules on boundaries clear of `B₂` is `Live` for `Σ₀` and false
for `Σ₁`. The observation added on `B₂` touches no record of `Σ₀`: its item was a query-level item,
and observing it moves it into the lower stratum, where the instance that derived it has a premise
that is only queried. So the answer is reclassified when its item enters `Σ`. The items of `Σ` keep
zero-leakage (`pi_mt4_selective_survival_closed`). The kernel reproduces the case
(`test_mt4_selective_survival_needs_items_of_sigma` in `test/query-stratification.test.ts`).

The boundaries are `0 = ⊤_B`; `1 = b` with the witnessed cover `{c₁, c₂} ▷ b`; `2 = B₁ ⊑ b`;
`3 = c₁ ⊑ B₁`; `4 = c₂ ⊑ b`, whose overlap with `B₁` is unknown; and `5 = B₂`, disjoint from `b`.
Every boundary has the handle `7`, and `CloseDomain(b)` holds. The cover is valid: every
sub-boundary of `b` is known to overlap one of its cells (`B₁` overlaps `c₁`).

* `Σ₀`: `+P(h)` on `c₁`, `-D(h)` on `c₂` and `+D(h)` on `B₁`. The query is the constrained universal
  `∀(x : b ⊓ [D(x)]) (P(x) ∨ R(x))`.
* On `c₁`, `P(h) ∨ R(h)` is `Live` by `∨` over the identity cover, and `D(h)` is inherited from
  `B₁`, so the `∀` generic rule concludes the universal on `c₁`. On `c₂`, `-D(h)` shuts its only
  instance, so the rule concludes it vacuously. Cover-Gluing over `{c₁, c₂}` concludes it on `b`,
  heredity passes it to `B₁`, and `∀E` with the inherited `+D(h)` concludes `W = P(h) ∨ R(h)` on
  `B₁`, where nothing else records it.
* `Σ₁` adds `-W` on `B₂`. That puts `W` into `U(Σ₁, ∅)`, and the `∀E` instance for `W` on `B₁` now
  has a conclusion in the lower stratum and a premise, the universal, that is only queried. The
  stratification removes it, and `W` on `B₁` is false.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 16384

/-- `a ⊑ x` among `0 = ⊤_B`, `1 = b`, `2 = B₁`, `3 = c₁`, `4 = c₂` and `5 = B₂`. -/
def qaRefines (a x : Nat) : Bool :=
  a == x || x == 0 || (x == 1 && (a == 2 || a == 3 || a == 4)) || (x == 2 && a == 3)

/-- The boundaries of `queriedAll₀`; `B₁ ⊓ c₂` is unknown, and every other pair that neither
refines is disjoint. -/
def queriedAllAlg : BoundaryAlgebra Nat where
  bounds := [0, 1, 2, 3, 4, 5]
  bot := 99
  declared := fun n => n ≤ 5
  refines := qaRefines
  meet := fun a b =>
    if qaRefines a b then .overlap a
    else if qaRefines b a then .overlap b
    else if (a == 2 && b == 4) || (a == 4 && b == 2) then .unknown
    else .disjoint
  handles := fun _ => [7]
  native := fun _ _ => false
  covers := fun b => if b = 1 then [[3, 4]] else []
  witnessed := judgedBy fun b => if b = 1 then [[3, 4]] else []

/-- `queriedAllAlg` meets the nine laws that `pieval` checks, Validity and `MeetSelf` among them. -/
theorem queriedAll_laws : (queriedAllAlg.lawsB.all fun l => l.2) = true := by decide

/-- `P(t)`, `R(t)` and `D(t)`. -/
def qaP (t : Term Nat) : Item Nat := .atom 1 [(0, t)]
def qaR (t : Term Nat) : Item Nat := .atom 2 [(0, t)]
def qaD (t : Term Nat) : Item Nat := .atom 3 [(0, t)]

/-- The query `∀(x : b ⊓ [D(x)]) (P(x) ∨ R(x))`. -/
def qaAll : Item Nat := .quantC .all 1 (.or (qaP (.bvar 0)) (qaR (.bvar 0))) (qaD (.bvar 0))

/-- Its instance `W = P(h) ∨ R(h)`. -/
def qaW : Item Nat := .or (qaP (.fvar 7)) (qaR (.fvar 7))

/-- `Σ₀`: `+P(h)` on `c₁`, `-D(h)` on `c₂`, `+D(h)` on `B₁`, and `CloseDomain(b)`. -/
def queriedAll₀ : State Nat :=
  mkState queriedAllAlg
    [⟨3, .pos, qaP (.fvar 7), 0⟩, ⟨4, .neg, qaD (.fvar 7), 0⟩, ⟨2, .pos, qaD (.fvar 7), 0⟩] [] [1]

/-- `Σ₁` adds `-W` on `B₂`. -/
def queriedAllExtra : List (Observation Nat) := [⟨5, .neg, qaW, 0⟩]

theorem queriedAll_checked : (evalPi queriedAll₀ [qaAll]).isOk = true ∧
    (evalPi (queriedAll₀.addObs queriedAllExtra) [qaAll]).isOk = true := by
  decide

/-- The rules of `Π(Σ₀)` whose heads lie on a boundary other than `⊤_B` and `B₂`. -/
def queriedAllPi : Program (PiAtom Nat) :=
  (pi queriedAll₀ [qaAll]).filter fun r => r.head.bnd != 0 && r.head.bnd != 5

/-- `W` on `B₁` is derived from the rules of `queriedAllPi`. -/
theorem queriedAll_derivable :
    memB (PiAtom.live 2 .pos qaW) (gamma queriedAllPi []) = true := by
  decide +kernel

/-- `W` on `B₁` is `Live` for `Σ₀`, and no `coll` atom of `Π(Σ₀)` has a rule whose premises are all
possibly true. -/
theorem queriedAll_values₀ :
    wfsValue (pi queriedAll₀ [qaAll]) (.live 2 .pos qaW) = .tt ∧
      collUnsupported (pi queriedAll₀ [qaAll]) = true := by
  decide +kernel

/-- `W` on `B₁` is false for `Σ₁`. -/
theorem queriedAll_values₁ :
    wfsValue (pi (queriedAll₀.addObs queriedAllExtra) [qaAll]) (.live 2 .pos qaW) = .ff := by
  decide +kernel

/-- Every boundary of `𝔅(Σ)` other than `⊤_B` and `B₂` is clear of `B₂`. -/
theorem queriedAll_clear {bn : Nat} (hb : bn ∈ queriedAllAlg.bounds) (h0 : bn ≠ 0) (h5 : bn ≠ 5) :
    queriedAllAlg.Clear 5 bn := by
  change bn ∈ [0, 1, 2, 3, 4, 5] at hb
  unfold BoundaryAlgebra.Clear
  rcases List.mem_cons.mp hb with rfl | hb
  · exact absurd rfl h0
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  rw [List.mem_singleton.mp hb] at h5
  exact absurd rfl h5

/-- **MT-4 (3) needs `U(Σ₀, ∅)`.** Every premise of `pi_mt4_selective_survival_closed` holds of
`queriedAll₀`, `-W` on `B₂` and the rules `queriedAllPi` but `hitems`: the item `W` of the added
observation lies in `U(Σ₀, Q)` and not in `U(Σ₀, ∅)`. `live(B₁, +, W)` is derived from rules whose
heads are clear of `B₂`, and it is true for `Σ₀` and false for `Σ₁`. -/
theorem queriedAll_refutes {M₀ M₁ : Interp (PiAtom Nat)}
    (hM₀ : IsWFM (pi queriedAll₀ [qaAll]) M₀)
    (hM₁ : IsWFM (pi (queriedAll₀.addObs queriedAllExtra) [qaAll]) M₁) :
    queriedAll₀.alg.TransOn ∧ queriedAll₀.alg.MeetBelow ∧ queriedAll₀.alg.WitnessedBelow 5 ∧
      queriedAll₀.alg.CoversWitnessed ∧ 5 ∈ queriedAll₀.alg.bounds ∧ queriedAll₀.ThmChained ∧
      (∀ o ∈ queriedAllExtra, queriedAll₀.alg.refines o.b 5 = true) ∧
      (∀ o ∈ queriedAllExtra, o.item.canon ∈ univ queriedAll₀ [qaAll]) ∧
      (∀ o ∈ queriedAllExtra, o.item.canon ∉ univ queriedAll₀ []) ∧
      universeClosed queriedAll₀ [] = true ∧
      universeClosed (queriedAll₀.addObs queriedAllExtra) [] = true ∧
      universeClosed queriedAll₀ [qaAll] = true ∧
      universeClosed (queriedAll₀.addObs queriedAllExtra) [qaAll] = true ∧
      (∀ b a, M₀.fls (.coll b a)) ∧ (∀ r ∈ queriedAllPi, r ∈ pi queriedAll₀ [qaAll]) ∧
      (∀ r ∈ queriedAllPi, queriedAll₀.alg.Clear 5 r.head.bnd) ∧
      Derivable queriedAllPi [] (.live 2 .pos qaW) ∧
      M₀.tru (.live 2 .pos qaW) ∧ M₁.fls (.live 2 .pos qaW) := by
  have htrans : queriedAllAlg.TransOn := BoundaryAlgebra.transOn_of_check (by decide)
  have hmeet : queriedAllAlg.MeetBelow := BoundaryAlgebra.meetBelow_of_check (by decide)
  have hwit : queriedAllAlg.WitnessedBelow 5 := by
    intro b _ cells hw c hc hr
    obtain ⟨cv, hcv, hsub⟩ := List.any_eq_true.mp hw
    have hc' : c ∈ cv := subB_iff.mp ((Bool.and_eq_true _ _).mp hsub).2 hc
    change cv ∈ (if b = 1 then [[3, 4]] else []) at hcv
    split at hcv
    · rw [List.mem_singleton.mp hcv] at hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · cases hr
      · rw [List.mem_singleton.mp hc'] at hr
        cases hr
    · exact absurd hcv List.not_mem_nil
  have hcw : queriedAllAlg.CoversWitnessed := by
    intro b _ cells hc
    change cells ∈ (if b = 1 then [[3, 4]] else []) at hc
    split at hc
    · next hb =>
      rw [List.mem_singleton.mp hc, hb]
      decide
    · exact absurd hc List.not_mem_nil
  have hx : Derivable queriedAllPi [] (.live 2 .pos qaW) :=
    mem_gamma.mp (memB_iff.mp queriedAll_derivable)
  obtain ⟨hv₀, hcoll⟩ := queriedAll_values₀
  have hv₁ := queriedAll_values₁
  refine ⟨htrans, hmeet, hwit, hcw, memB_iff.mp (by decide), noThm_chained rfl, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide, coll_false_of_check hM₀ hcoll,
    fun r hr => (List.mem_filter.mp hr).1, ?_, hx, (hM₀.of_wfsValue _).1 hv₀, ?_⟩
  · intro o ho
    rw [List.mem_singleton.mp ho]
    rfl
  · intro o ho
    rw [List.mem_singleton.mp ho]
    exact memB_iff.mp (by decide)
  · intro o ho
    rw [List.mem_singleton.mp ho]
    exact memB_false.mp (by decide)
  · intro r hr
    have hf := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hr).2
    have hb := (piOn_atoms (pi_sub (List.mem_filter.mp hr).1) r.head (List.mem_cons_self ..)).1
    refine queriedAll_clear hb (fun h => ?_) (fun h => ?_)
    · rw [h] at hf
      cases hf.1
    · rw [h] at hf
      cases hf.2
  · exact (hM₁.of_wfsValue _).2.1 hv₁

end ULFormal.Pi.Examples
