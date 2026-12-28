import ULFormal.Pi.ExamplesMT7Between

/-!
# Examples for the gate of `RefineBoundary` (CORE-23)

The request `linkReq` of `ULFormal.Pi.ExamplesMT7Links`, and for an identity the request `identityReq`, on
small states, each beside a state like it where the answer is another.

* **Certain and possible.** A theorem contradicts an observation, and no evidence settles that conflict.
  What holds in `Π(Σ, Q)` through the collision of the two is possible and not certain, and M1(iv) is not
  met (`certain_beside_possible`, `contested_unbound`).
* **The parents of a refinement target** (`twoParents_refused`, `twoParents_unread`,
  `oneParent_admitted`).
* **A stage without an evaluation** (`failedStage_refused`, `failedStage_admitted`).
* **Opposite records on two boundaries whose meet is ambiguous** (`crossedMeet_refused`,
  `crossedMeet_admitted`).
* **What a proof introduces** (CORE-22, item 3). A reflection links as a ground that the theorem requires
  does (`introducedReflection_refused`, `introducedReflection_admitted`). An identity does not
  (`introducedIdentity_admitted`), unless the theorem requires it (`requiredIdentity_refused`).
* **A revision obligation** that `Π(Σ)` holds is one of the check (`nonvacuous_obligation_of_true`).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- `restAlg` without `swan_101`, so that `Rest` keeps no handle and the programs stay small. -/
def soloAlg : BoundaryAlgebra Nat := { restAlg with handles := fun d => if d = 0 then [5] else [] }

/-- `-White(swan_402)` and `+FoundInLake7(swan_402)` on `⊤_B` over `A`, as in `bare`, and then `obs`. -/
def soloWith (A : BoundaryAlgebra Nat) (obs : List (Observation Nat)) : State Nat :=
  mkState A (⟨0, .neg, subj 10 5, 0⟩ :: ⟨0, .pos, subj 11 5, 1⟩ :: obs) [] []

/-- `Raining`, an item about no handle. -/
def raining : Item Nat := .atom 14 []

/-! ## Certain and possible -/

/-- A recorded theorem `-FoundInLake7(swan_402)` on `⊤_B` that requires `+Raining`. -/
def absentIfRaining : RecordedTheorem Nat := ⟨0, .neg, subj 11 5, [], [⟨0, .pos, raining⟩], [], []⟩

/-- A recorded theorem `-Raining` on `⊤_B` that requires nothing. -/
def notRaining : RecordedTheorem Nat := ⟨0, .neg, raining, [], [], [], []⟩

/-- `+Raining` observed and both theorems recorded. In `Π(Σ)` the second is in `Collision` with that
observation, so that the first concludes nothing against `+FoundInLake7(swan_402)`. -/
def contested : State Nat :=
  { soloWith soloAlg [⟨0, .pos, raining, 2⟩] with theorems := [absentIfRaining, notRaining] }

/-- What the check of `linkReq` reads of `contested` for M1(iv). -/
def contestedRead : GateRead Nat := gateRead contested linkReq (linkReq.bindQuery soloAlg)

/-- `-White(swan_402)` is certain. `-δ(swan_402)` is `Live` in `Π(Σ, Q)`, and only possible for the check:
the collision that keeps the first theorem out rests on the second, which is no evidence. -/
theorem certain_beside_possible :
    .live 0 .neg (subj 10 5) ∈ contestedRead.certain ∧
      .live 0 .neg (linkReq.inst 5) ∈ contestedRead.possible ∧
      .live 0 .neg (linkReq.inst 5) ∉ contestedRead.certain ∧
      .live 0 .neg (linkReq.inst 5) ∈ (wfs (pi contested (linkReq.bindQuery soloAlg))).1 := by
  have h : (let w := contestedRead
      (memB (.live 0 .neg (subj 10 5)) w.certain && memB (.live 0 .neg (linkReq.inst 5)) w.possible) &&
        !memB (.live 0 .neg (linkReq.inst 5)) w.certain) = true := by decide +kernel
  obtain ⟨h, h₃⟩ := bool_and_eq_true h
  obtain ⟨h₁, h₂⟩ := bool_and_eq_true h
  exact ⟨memB_iff.mp h₁, memB_iff.mp h₂, memB_false.mp (bool_not_eq_true h₃),
    memB_iff.mp (by decide +kernel)⟩

/-- So the request is refused by M1(iv), which asks for a certain `Live -δ` of the handle that it excises. -/
theorem contested_unbound : m1m2Verdict contested linkReq = .unboundCriterion := by decide +kernel

/-! ## The parents of a refinement target -/

/-- `soloAlg` with a boundary `2` between `⊤_B` and `Rest`, and `Rest` declared with the parents `ps`. -/
def parentsAlg (ps : List Nat) : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2
  refines := fun a b => a == b || b == 0 || (a == 1 && b == 2)
  meet := fun a b => if a = b then .overlap a else if a = 0 then .overlap b else if b = 0 then .overlap a
    else .overlap 1
  handles := fun d => if d = 0 then [5] else []
  native := fun _ _ => false
  covers := fun _ => []
  parents := fun d => if d = 1 then ps else []

/-- The two observations over `parentsAlg`, with `Rest` marked as a refinement target. -/
def parentsState (ps : List Nat) : State Nat := { soloWith (parentsAlg ps) [] with targets := [1] }

/-- `Rest` declared below both `2` and `⊤_B`. -/
theorem twoParents_refused : m1m2Verdict (parentsState [2, 0]) linkReq = .targetParents := by
  decide +kernel

/-- What a record of the request owes cannot be read there either. -/
theorem twoParents_unread : (parentsState [2, 0]).keptOf linkReq = .error (.targetParents 1) := rfl

/-- One parent, named twice. -/
theorem oneParent_admitted : m1m2Verdict (parentsState [2, 2]) linkReq = .admitted := by
  decide +kernel

/-! ## A stage without an evaluation -/

/-- The two observations with the reflection of `+Raining` tracked, and `failed` the reflections on a stage
that has no evaluation. -/
def stageState (failed : List (Item Nat)) : State Nat :=
  { soloWith soloAlg [] with
    history := [reflAt0 raining]
    gate := fun _ => ⟨soloAlg, soloAlg, [], [], [], [], failed⟩ }

/-- The reflection that a refusal `failedStage` names. -/
def Refusal.stage : Refusal Nat → Option (Item Nat)
  | .failedStage a => some a
  | _ => none

theorem failedStage_refused :
    (m1m2Refusal (stageState [reflAt0 raining]) linkReq).bind Refusal.stage = some (reflAt0 raining) := by
  decide +kernel

/-- The same state with every stage evaluated. -/
theorem failedStage_admitted : m1m2Verdict (stageState []) linkReq = .admitted := by decide +kernel

/-! ## An ambiguous meet -/

/-- `soloAlg` with a second boundary `2` below `⊤_B`, whose meet with `Rest` is ambiguous. -/
def crossedAlg : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2
  refines := fun a b => a == b || b == 0
  meet := fun a b => if a = b then .overlap a else if a = 0 then .overlap b else if b = 0 then .overlap a
    else .ambiguous
  handles := fun d => if d = 0 then [5] else []
  native := fun _ _ => false
  covers := fun _ => []

/-- The two observations over `crossedAlg`, with `+Raining` on `Rest`, and `Raining` with the sign `p` on
`2`. -/
def crossedState (p : Pol) : State Nat :=
  soloWith crossedAlg [⟨1, .pos, raining, 2⟩, ⟨2, p, raining, 3⟩]

/-- The two boundaries that a refusal `crossedMeet` names. -/
def Refusal.crossed : Refusal Nat → Option (Nat × Nat)
  | .crossedMeet b c => some (b, c)
  | _ => none

/-- Opposite records: whether the two boundaries overlap would have to be known. -/
theorem crossedMeet_refused :
    (m1m2Refusal (crossedState .neg) linkReq).bind Refusal.crossed = some (1, 2) := by decide +kernel

/-- The same record on both. -/
theorem crossedMeet_admitted : m1m2Verdict (crossedState .pos) linkReq = .admitted := by
  decide +kernel

/-! ## What a proof introduces -/

/-- The two observations and a recorded theorem `+∀(x : Rest) White(x)` on `Rest`, whose proof introduces the
reflection of `+a`, whose stage lies ahead. -/
def introducing (a : Item Nat) : State Nat :=
  { soloWith soloAlg [] with
    theorems := [⟨1, .pos, .quant .all 1 (subjX 10), [], [], [], [.ground ⟨1, .pos, reflAt0 a⟩]⟩] }

/-- The reflection of `+FoundInLake7(swan_402)` judges what `δ` names. -/
theorem introducedReflection_refused : m1m2Verdict (introducing (subj 11 5)) linkReq = .circular := by
  decide +kernel

/-- That of `+Raining` does not. -/
theorem introducedReflection_admitted : m1m2Verdict (introducing raining) linkReq = .admitted := by
  decide +kernel

/-- `RefineBoundary(⊤_B → Rest)` by `δ = x ≈ swan_101` for `∀(x : ⊤_B) Raining`, over `restAlg`. -/
def identityReq : Refinement Nat := ⟨0, 1, .quant .all 0 raining, 14, .equiv 0 (.bvar 0) (.fvar 6)⟩

/-- `swan_101 ≈ swan_101` on `⊤_B`, whose literal is the one of `δ`. -/
def same101 : Ground Nat := ⟨0, .pos, .equiv 0 (.fvar 6) (.fvar 6)⟩

/-- `-Raining` and `-(swan_402 ≈ swan_101)` on `⊤_B`, and a recorded theorem `+Raining` on `Rest` that
requires `grounds` and whose proof introduces `own`. -/
def identityState (grounds own : List (Ground Nat)) : State Nat :=
  { mkState restAlg [⟨0, .neg, raining, 0⟩, ⟨0, .neg, .equiv 0 (.fvar 5) (.fvar 6), 1⟩] [] [] with
    theorems := [⟨1, .pos, raining, [], grounds, [], own.map .ground⟩] }

/-- A proof that introduces the identity: every state grounds it without a record, and it links nothing. -/
theorem introducedIdentity_admitted :
    m1m2Verdict (identityState [] [same101]) identityReq = .admitted := by decide +kernel

/-- A theorem that requires it. -/
theorem requiredIdentity_refused :
    m1m2Verdict (identityState [same101] []) identityReq = .circular := by decide +kernel

/-! ## A revision obligation -/

/-- `bare` with the request recorded, and `+FoundInLake7(swan_101)` observed after. -/
def owing : State Nat := ((bareWith []).refine linkReq).observe ⟨0, .pos, subj 11 6, 2⟩

theorem owing_closed :
    universeClosed owing [] = true ∧ universeClosed owing (linkReq.bindQuery owing.alg) = true := by
  decide +kernel

/-- **Non-vacuity of `refinementObligations_of_true`.** `-δ(swan_101)` is `Live` in `Π(Σ, Q)`, so the
request owes a revision on `swan_101`. -/
theorem nonvacuous_obligation_of_true : (linkReq, 6) ∈ refinementObligations owing := by
  have hk : (owing.keptOf linkReq).toOption.isSome = true := by decide +kernel
  cases hr : owing.keptOf linkReq with
  | error e => rw [hr] at hk; exact nomatch hk
  | ok vs =>
    exact refinementObligations_of_true hr (noLoosening owing_closed.1 owing_closed.2 rfl rfl)
      (wfsInterp_isWFM _) (List.mem_singleton_self _) (List.mem_singleton_self _)
      (memB_iff.mp (by decide +kernel))

end ULFormal.Pi.Examples
