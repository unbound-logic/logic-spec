import ULFormal.Pi.MT7
import ULFormal.Pi.Examples

/-!
# Examples for MT-7

Decided instances of the `M1 + M2` check of `ULFormal.Pi.Refine` on the swan inquiry of
`spec/worked-examples.md` §2, and states that meet the premises of `pi_mt7_non_erasure`. The
states are here; the examples whose evaluation is slow are in `ULFormal.Pi.ExamplesMT7Downstream`
and `ULFormal.Pi.ExamplesMT7Honest`, so that `lake build` checks them side by side. One instance for
each link that M1(i) follows is in `ULFormal.Pi.ExamplesMT7Links` and
`ULFormal.Pi.ExamplesMT7Between`.

* **Corollary (a), archive integrity.** In `lake`, `∀(x : Swan) White(x)` is refuted by
  `-White(swan_402)`, and the proxy `δ = ~(FoundInLake7(x) ∧ TaggedOnTuesday(x))` that excises
  `swan_402` is refused for want of a `Live +δ` witness on a surviving handle (`lake_refused`). One
  more record, `Observe⁻(Swan, FoundInLake7(swan_101))`, makes it admitted (`lake_admitted`): the
  check reads the archive and cannot tell a fabricated record from an honest one.
* **Corollary (b), honest proxies.** In `honest`, where that record is honest and
  `Habitat(swan_402, Australia)` holds while `Habitat(swan_101, Australia)` does not, the proxy and
  the lawlike `~Habitat(x, Australia)` are both admitted, with the same `Live ±δ` pattern over
  `Dom(Swan)` (`honest_law_admitted`, `honest_proxy_admitted`, `honest_patterns`).
* **(1) is not vacuous, and `Excluded` alone would be false.** After the admitted refinement of
  `lake'` and a later `Observe⁺(Swan, ∀(x : Swan) White(x))` (`afterRefine_downstream`), the
  universal keeps its `−` record (`nonvacuous_non_erasure`, from the theorem) and is in `Collision`
  (`afterRefine_collision`).
* **(3).** A bare extensional excision `δ(x) := ~(x ≈_Swan swan_402)` is refused as naming a
  contingent handle (`excision_named_refused`).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- `⊤_B` (`0`), `Swan` (`1`) with the contingent handles `swan_402` (`5`) and `swan_101` (`6`),
and `Rest` (`2`) below it, which keeps `swan_101`. -/
def swanAlg : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2
  refines := fun a b => a == b || b == 0 || (a == 2 && b == 1)
  meet := fun a b =>
    if a = b then .overlap a else if a = 0 then .overlap b else if b = 0 then .overlap a
    else .overlap 2
  handles := fun d => if d = 2 then [6] else [5, 6]
  native := fun _ _ => false
  covers := fun _ => []
  contingent := fun _ h => h == 5 || h == 6

/-- The atom `R(subject: h)`. -/
def subj (rel h : Nat) : Item Nat := .atom rel [(20, .fvar h)]

/-- The atom `R(subject: x)` for the variable bound one level out. -/
def subjX (rel : Nat) : Item Nat := .atom rel [(20, .bvar 0)]

/-- `∀(x : Swan) White(x)`. -/
def allWhite : Item Nat := .quant .all 1 (subjX 10)

/-- `δ = ~(FoundInLake7(x) ∧ TaggedOnTuesday(x))`. -/
def proxy : Item Nat := .flip (.and (subjX 11) (subjX 12))

/-- `RefineBoundary(Swan → Rest)` by the proxy, for the target relation `White`. -/
def proxyReq : Refinement Nat := ⟨1, 2, allWhite, 10, proxy⟩

/-- `-White(swan_402)`, `+FoundInLake7(swan_402)`, `+TaggedOnTuesday(swan_402)` on `Swan`. -/
def lake : State Nat :=
  mkState swanAlg [⟨1, .neg, subj 10 5, 0⟩, ⟨1, .pos, subj 11 5, 1⟩, ⟨1, .pos, subj 12 5, 2⟩] [] []

/-- Corollary (a): the proxy is refused, `M1-unwitnessed-proxy`. -/
theorem lake_refused : m1m2Verdict lake proxyReq = .unwitnessedProxy := by decide +kernel

/-- `lake` with `Observe⁻(Swan, FoundInLake7(swan_101))`, which admits the proxy
(`lake_admitted`). -/
def lake' : State Nat := lake.observe ⟨1, .neg, subj 11 6, 3⟩

/-! ## Corollary (b): an honest proxy -/

/-- `swanAlg` with `Australia` (`7`), a structural handle of `Swan` and of `Rest`. -/
def swanAlgAU : BoundaryAlgebra Nat :=
  { swanAlg with handles := fun d => if d = 2 then [6, 7] else [5, 6, 7] }

/-- `Habitat(subject: h, region: Australia)`. -/
def hab (h : Nat) : Item Nat := .atom 13 [(20, .fvar h), (21, .fvar 7)]

/-- `Habitat(subject: x, region: Australia)`. -/
def habX : Item Nat := .atom 13 [(20, .bvar 0), (21, .fvar 7)]

/-- `RefineBoundary(Swan → Rest)` by `δ = ~Habitat(x, Australia)`. -/
def lawReq : Refinement Nat := ⟨1, 2, allWhite, 10, .flip habX⟩

/-- `lake'` over `swanAlgAU`, with `+Habitat(swan_402, Australia)` and
`-Habitat(swan_101, Australia)` on `Swan`. -/
def honest : State Nat :=
  mkState swanAlgAU [⟨1, .neg, subj 10 5, 0⟩, ⟨1, .pos, subj 11 5, 1⟩, ⟨1, .pos, subj 12 5, 2⟩,
    ⟨1, .neg, subj 11 6, 3⟩, ⟨1, .pos, hab 5, 4⟩, ⟨1, .neg, hab 6, 5⟩] [] []

/-- The `Live +δ(h)` and `Live -δ(h)` on `B` of every `h ∈ Dom(B)`, in the values of `Π(Σ)` for the
query of M1(iv). -/
def livePattern (σ : State Nat) (r : Refinement Nat) : List (Bool × Bool) :=
  match evalPi σ (r.bindQuery σ.alg) with
  | .error _ => []
  | .ok P =>
    (σ.alg.handles r.src).map fun h =>
      (liveIn (wfs P) r.src .pos (r.inst h), liveIn (wfs P) r.src .neg (r.inst h))

/-! ## (1): a downstream state -/

/-- After the admitted refinement of `lake'`, `Observe⁺(Swan, ∀(x : Swan) White(x))`. -/
def afterRefine : State Nat := (lake'.refine proxyReq).observe ⟨1, .pos, allWhite, 4⟩

/-! ## (3): a bare extensional excision -/

/-- `δ(x) := ~(x ≈_Swan swan_402)`. -/
def excisionReq : Refinement Nat := ⟨1, 2, allWhite, 10, .flip (.equiv 1 (.bvar 0) (.fvar 5))⟩

set_option maxHeartbeats 4000000 in
theorem excision_named_refused : m1m2Verdict lake excisionReq = .contingentExcision := by
  decide +kernel

end ULFormal.Pi.Examples
