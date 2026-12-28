import ULFormal.Pi.ExamplesMT7
import ULFormal.Pi.GateNoLoosening

/-!
# Examples for MT-7 (2): the links that M1(i) follows

One request, `RefineBoundary(⊤_B → Rest)` by `δ = ~FoundInLake7(x)` for the universal
`∀(x : ⊤_B) White(x)`, on small states. It is admitted on `bare`, which adds no law
(`bare_admitted`). Each of the others adds one law or one record to `bare`, so that a refusal
`circular` comes from that alone, and beside each refusal stands an admission of the same request
with a law of the same kind that is no path to `+White` on `Rest`.

* **Links on a boundary** (CORE-22, item 2): a conditional (`conditional_refused`,
  `conditional_admitted`), a universal with a domain constraint (`constrained_refused`,
  `constrained_admitted`), and an incompatibility read from either side (`incompatible_refused`,
  `incompatible_admitted`, `incompatible'_refused`, `incompatible'_admitted`). All are registered on
  `⊤_B`, so that the path to `Rest` ends with a move down.
* **The target alone** (`onTarget_refused`): a conditional on `Rest` and not on `⊤_B`.

The moves up a cover, the congruences, the recorded theorems and the reflections are in
`ULFormal.Pi.ExamplesMT7Between`, so that no module holds the evaluations of all of them.

`nonvacuous_linkReach` gives a path of M1(i) step by step, and `conditional_not_met` reads from it that
the conditions of the check fail; `nonvacuous_nonCircular` reads M1(i) off an admission. So the condition
`nonCircular` holds in one state and fails in another.
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-- `⊤_B` (`0`) with the handles `swan_402` (`5`) and `swan_101` (`6`), and `Rest` (`1`) below it,
which keeps `swan_101`. No handle is contingent, so that M1(iii) does not run. -/
def restAlg : BoundaryAlgebra Nat where
  bounds := [0, 1]
  bot := 99
  declared := fun n => n == 0 || n == 1
  refines := fun a b => a == b || b == 0
  meet := fun a b => if a = b then .overlap a else .overlap 1
  handles := fun d => if d = 0 then [5, 6] else [6]
  native := fun _ _ => false
  covers := fun _ => []

/-- `∀(x : ⊤_B) White(x)`. -/
def everyWhite : Item Nat := .quant .all 0 (subjX 10)

/-- `RefineBoundary(⊤_B → Rest)` by `δ = ~FoundInLake7(x)`. Its one literal is `-FoundInLake7`. -/
def linkReq : Refinement Nat := ⟨0, 1, everyWhite, 10, .flip (subjX 11)⟩

/-- `-White(swan_402)` and `+FoundInLake7(swan_402)` on `⊤_B`, which refute the universal and excise
`swan_402`, and then `obs`. -/
def bareWith (obs : List (Observation Nat)) : State Nat :=
  mkState restAlg (⟨0, .neg, subj 10 5, 0⟩ :: ⟨0, .pos, subj 11 5, 1⟩ :: obs) [] []

/-- Without a law, no path leads from `-FoundInLake7` anywhere. -/
theorem bare_admitted : m1m2Verdict (bareWith []) linkReq = .admitted := by decide +kernel

/-! ## A conditional -/

/-- `~FoundInLake7(swan_101) → White(swan_101)`, a law that gives the claim for what is not known to
be found there. -/
def alias101 : Item Nat := .imp (.flip (subj 11 6)) (subj 10 6)

/-- `bare` with that law on the boundary `b`. -/
def aliasOn (b : Nat) : State Nat := bareWith [⟨b, .pos, alias101, 2⟩]

/-- A conditional on `⊤_B` from the criterion to the claim: `(⊤_B, -FoundInLake7)`, `(⊤_B, +White)`,
`(Rest, +White)`. -/
theorem conditional_refused : m1m2Verdict (aliasOn 0) linkReq = .circular := by decide +kernel

/-- Its converse links the claim to the criterion and not the criterion to the claim. -/
theorem conditional_admitted :
    m1m2Verdict (bareWith [⟨0, .pos, .imp (subj 10 6) (.flip (subj 11 6)), 2⟩]) linkReq =
      .admitted := by decide +kernel

/-- **A link on the target alone**: the same law on `Rest`, and not on `⊤_B`, is a path to the claim on
`Rest`. -/
theorem onTarget_refused : m1m2Verdict (aliasOn 1) linkReq = .circular := by decide +kernel

/-! ## A universal with a domain constraint -/

/-- `∀(y : ⊤_B ⊓ [~FoundInLake7(y)]) White(y)`: from the constraint to the body. -/
theorem constrained_refused :
    m1m2Verdict (bareWith [⟨0, .pos, .quantC .all 0 (subjX 10) (.flip (subjX 11)), 2⟩]) linkReq =
      .circular := by decide +kernel

/-- The same constraint with the body `TaggedOnTuesday(y)`: a consequence of the criterion that is not
the claim. -/
theorem constrained_admitted :
    m1m2Verdict (bareWith [⟨0, .pos, .quantC .all 0 (subjX 12) (.flip (subjX 11)), 2⟩]) linkReq =
      .admitted := by decide +kernel

/-! ## An incompatibility -/

/-- `bare` with `a ⊥ c` on `⊤_B`. -/
def withIncompatibility (a c : Item Nat) : State Nat :=
  { bareWith [] with incompatibilities := [⟨0, a, c⟩] }

/-- `~FoundInLake7(swan_101) ⊥ ~White(swan_101)`: from the left side to the opposite of the right,
`+White`. -/
theorem incompatible_refused :
    m1m2Verdict (withIncompatibility (.flip (subj 11 6)) (.flip (subj 10 6))) linkReq =
      .circular := by decide +kernel

/-- `~FoundInLake7(swan_101) ⊥ White(swan_101)`: from the left side to `-White`, which is no literal of
the claim. -/
theorem incompatible_admitted :
    m1m2Verdict (withIncompatibility (.flip (subj 11 6)) (subj 10 6)) linkReq = .admitted := by
  decide +kernel

/-- `~White(swan_101) ⊥ ~FoundInLake7(swan_101)`: from the right side to the opposite of the left. -/
theorem incompatible'_refused :
    m1m2Verdict (withIncompatibility (.flip (subj 10 6)) (.flip (subj 11 6))) linkReq =
      .circular := by decide +kernel

/-- `White(swan_101) ⊥ ~FoundInLake7(swan_101)`: from the right side to `-White`. -/
theorem incompatible'_admitted :
    m1m2Verdict (withIncompatibility (subj 10 6) (.flip (subj 11 6))) linkReq = .admitted := by
  decide +kernel

/-! ## The condition is met and fails -/

/-- The query set of M1(i) for `linkReq`: the universal, `~FoundInLake7(swan_402)` and
`~FoundInLake7(swan_101)`. -/
abbrev linkQuery : List (Item Nat) := linkReq.bindQuery restAlg

/-- The path of `conditional_refused`, step by step: the literal of `δ` on `⊤_B`, the conditional, and
the move down to `Rest`, where `+White` is a literal of the claim. -/
theorem nonvacuous_linkReach :
    LinkReach (aliasOn 0) linkQuery (wfsInterp (pi (aliasOn 0) linkQuery)) linkReq.criterion
      (linkReq.dst, (.pos, .rel 10)) :=
  .step (.step (.start (d := 0) (l := (.neg, .rel 11)) (List.mem_cons_self ..)
      (List.mem_singleton_self _))
    (.conditional (x := .flip (subj 11 6)) (c := subj 10 6) (List.mem_cons_self ..)
      (canon_mem_univ (x := alias101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
      (memB_iff.mp (by decide +kernel)) (List.mem_singleton_self _) (List.mem_singleton_self _)))
    (.down (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl)

/-- With that law the conditions of the check do not hold, by M1(i) alone. -/
theorem conditional_not_met : ¬ M1M2Conditions (aliasOn 0) linkReq := fun h =>
  h.nonCircular.2 _ (wfsInterp_isWFM _) (.pos, .rel 10) (List.mem_singleton_self _)
    nonvacuous_linkReach

/-- `bare` meets what `noLoosening` asks of a state, for both query sets of M1. -/
theorem bare_closed :
    universeClosed (bareWith []) [] = true ∧ universeClosed (bareWith []) linkQuery = true ∧
      universeClosed (bareWith []) (linkReq.probes restAlg) = true := by decide +kernel

/-- M1(i) read off the admission on `bare`: no literal of the claim is reached on `Rest`, although `δ`
starts a path there. -/
theorem nonvacuous_nonCircular :
    LinkReach (bareWith []) linkQuery (wfsInterp (pi (bareWith []) linkQuery)) linkReq.criterion
        (linkReq.dst, (.neg, .rel 11)) ∧
      ¬ LinkReach (bareWith []) linkQuery (wfsInterp (pi (bareWith []) linkQuery)) linkReq.criterion
        (linkReq.dst, (.pos, .rel 10)) :=
  ⟨.start (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (List.mem_singleton_self _),
    (m1m2_sound (noLoosening bare_closed.1 bare_closed.2.1 rfl rfl)
      (noLoosening bare_closed.1 bare_closed.2.2 rfl rfl)
      (m1m2_of_verdict bare_admitted)).nonCircular.2 _ (wfsInterp_isWFM _)
      (.pos, .rel 10) (List.mem_singleton_self _)⟩

end ULFormal.Pi.Examples
