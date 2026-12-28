import ULFormal.Pi.ExamplesMT7Links

/-!
# Examples for MT-7 (2): covers, congruences, theorems and reflections

The rest of the examples of `ULFormal.Pi.ExamplesMT7Links`, which says how they are built. The request
and the state `bare` are the same, but for the congruences, which have a request and a state of their own.

* **The move up a cover** (CORE-22, item 1): a law on a cell of a witnessed cover of `Rest`
  (`cell_refused`), and the same law without the cover (`belowTarget_admitted`).
* **A congruence** (item 2): a criterion `x ≈ swan_101` reaches what is `Live` of a native relation
  (`congruence_refused`), with the sign it is `Live` with (`congruence_admitted`).
* **A recorded theorem in force** (item 3): from a base observation it names (`theoremBase_refused`;
  `theoremBase_admitted` without the observation, so that the theorem is not in force) and from a ground
  it requires (`theoremGround_refused`; `theoremGround_admitted` with a ground that is no literal of
  `δ`).
* **A reflection of a stage that has closed** (item 3): what touched its item there is data
  (`State.reflectionLinks`), and that alone decides (`closedReflection_refused`,
  `closedReflection_admitted`).
* **A reflection of a stage that lies ahead** (item 3): a link when `δ` touches what it judges
  (`reflectionAhead_refused`, `reflectionAhead_admitted`), also through a reflection that is tracked
  (`reflectionThrough_refused`, `reflectionThrough_admitted`). One without a stage is no link
  (`stageless_admitted`).
-/

namespace ULFormal.Pi.Examples

open ULFormal ULFormal.Pi

set_option maxRecDepth 8192

/-! ## A cover -/

/-- `Rest` (`1`) below `⊤_B` (`0`), and a boundary `2` below `Rest` that alone covers it when `covered`.
Only `⊤_B` has a handle, `swan_402`, which keeps the programs small. -/
def cellAlg (covered : Bool) : BoundaryAlgebra Nat where
  bounds := [0, 1, 2]
  bot := 99
  declared := fun n => n == 0 || n == 1 || n == 2
  refines := fun a b => a == b || b == 0 || (a == 2 && b == 1)
  meet := fun a b => .overlap (max a b)
  handles := fun d => if d = 0 then [5] else []
  native := fun _ _ => false
  covers := fun d => if covered && d == 1 then [[2]] else []
  witnessed := fun d cells => covered && d == 1 && cells == [2]

/-- `bare` over `cellAlg`, with `∀(y : 2 ⊓ [~FoundInLake7(y)]) White(y)` on the cell `2`, below the
target. -/
def cellLaw (covered : Bool) : State Nat :=
  mkState (cellAlg covered) [⟨0, .neg, subj 10 5, 0⟩, ⟨0, .pos, subj 11 5, 1⟩,
    ⟨2, .pos, .quantC .all 2 (subjX 10) (.flip (subjX 11)), 2⟩] [] []

/-- The law gives the claim on the cell, and the cover takes it to `Rest`. -/
theorem cell_refused : m1m2Verdict (cellLaw true) linkReq = .circular := by decide +kernel

/-- Without the cover, the same law below the target refuses nothing. -/
theorem belowTarget_admitted : m1m2Verdict (cellLaw false) linkReq = .admitted := by decide +kernel

/-! ## A congruence -/

/-- `restAlg` with `White` native to `⊤_B`. -/
def nativeAlg : BoundaryAlgebra Nat := { restAlg with native := fun d r => d == 0 && r == 10 }

/-- `RefineBoundary(⊤_B → Rest)` by `δ = x ≈ swan_101`, on `⊤_B`. -/
def congruenceReq : Refinement Nat := ⟨0, 1, everyWhite, 10, .equiv 0 (.bvar 0) (.fvar 6)⟩

/-- `-White(swan_402)` and `-(swan_402 ≈ swan_101)` on `⊤_B`, and then `obs`. -/
def congruenceWith (obs : List (Observation Nat)) : State Nat :=
  mkState nativeAlg (⟨0, .neg, subj 10 5, 0⟩ :: ⟨0, .neg, .equiv 0 (.fvar 5) (.fvar 6), 1⟩ :: obs)
    [] []

/-- With `+White(swan_101)` on `Rest`, what is congruent to `swan_101` is white there. -/
theorem congruence_refused :
    m1m2Verdict (congruenceWith [⟨1, .pos, subj 10 6, 2⟩]) congruenceReq = .circular := by
  decide +kernel

/-- Without it `White` is `Live` with the sign `-` alone, by the counterexample, and the congruence leads
to `-White`. -/
theorem congruence_admitted : m1m2Verdict (congruenceWith []) congruenceReq = .admitted := by
  decide +kernel

/-! ## A recorded theorem -/

/-- `-FoundInLake7(swan_101)` on `⊤_B`. -/
def notFound101 : Observation Nat := ⟨0, .neg, subj 11 6, 2⟩

/-- A recorded theorem `+White(swan_101)` on `Rest`, with the bases and grounds given. -/
def whiteTheorem (bases : List (Observation Nat)) (grounds : List (Ground Nat)) :
    RecordedTheorem Nat := ⟨1, .pos, subj 10 6, bases, grounds, [], []⟩

/-- `bareWith obs` with `t` recorded. -/
def withTheorem (t : RecordedTheorem Nat) (obs : List (Observation Nat)) : State Nat :=
  { bareWith obs with theorems := [t] }

/-- A theorem that names `-FoundInLake7(swan_101)`, which is in force: from `(⊤_B, -FoundInLake7)` to
`(Rest, +White)`, with nothing on `⊤_B` that leads to `White`. -/
theorem theoremBase_refused :
    m1m2Verdict (withTheorem (whiteTheorem [notFound101] []) [notFound101]) linkReq = .circular := by
  decide +kernel

/-- The same theorem without the observation it names is not in force. -/
theorem theoremBase_admitted :
    m1m2Verdict (withTheorem (whiteTheorem [notFound101] []) []) linkReq = .admitted := by
  decide +kernel

/-- A theorem that requires the ground `-FoundInLake7(swan_101)` on `⊤_B`. -/
theorem theoremGround_refused :
    m1m2Verdict (withTheorem (whiteTheorem [] [⟨0, .neg, subj 11 6⟩]) []) linkReq = .circular := by
  decide +kernel

/-- One that requires `-TaggedOnTuesday(swan_101)`, no literal of `δ`. -/
theorem theoremGround_admitted :
    m1m2Verdict (withTheorem (whiteTheorem [] [⟨0, .neg, subj 12 6⟩]) []) linkReq = .admitted := by
  decide +kernel

/-! ## Reflections -/

/-- `Refl_0@Σ_0(⊤_B ⊩+ A)`. -/
def reflAt0 (a : Item Nat) : Item Nat := .refl 0 (some 0) 0 (.pol .pos) a

/-- `bare` with the law `a → White(swan_101)` on `⊤_B`, the reflection links `ls`, and `past` tracked. -/
def lawFrom (a : Item Nat) (ls : List (Lit Nat × Item Nat)) (past : List (Item Nat)) : State Nat :=
  { bareWith [⟨0, .pos, .imp a (subj 10 6), 2⟩] with reflectionLinks := ls, history := past }

/-- The reflection of `+TaggedOnTuesday(swan_101)`, whose stage has closed: `-FoundInLake7` touched
`TaggedOnTuesday` there. Nothing in force now joins the two. -/
theorem closedReflection_refused :
    m1m2Verdict (lawFrom (reflAt0 (subj 12 6)) [((.neg, .rel 11), reflAt0 (subj 12 6))] [])
      linkReq = .circular := by decide +kernel

/-- The same reflection, whose stage has closed too: only its own `TaggedOnTuesday` touched the item it
judges. -/
theorem closedReflection_admitted :
    m1m2Verdict (lawFrom (reflAt0 (subj 12 6)) [((.pos, .rel 12), reflAt0 (subj 12 6))] [])
      linkReq = .admitted := by decide +kernel

/-- The reflection of `+FoundInLake7(swan_101)`, whose stage lies ahead: it judges what `δ` names. -/
theorem reflectionAhead_refused :
    m1m2Verdict (lawFrom (reflAt0 (subj 11 6)) [] []) linkReq = .circular := by decide +kernel

/-- The reflection of `+TaggedOnTuesday(swan_101)`, whose stage lies ahead: `δ` touches nothing that it
judges. -/
theorem reflectionAhead_admitted :
    m1m2Verdict (lawFrom (reflAt0 (subj 12 6)) [] []) linkReq = .admitted := by decide +kernel

/-- `Refl_0(⊤_B ⊩+ FoundInLake7(swan_101))`, without a stage, takes no value and gives no link. -/
theorem stageless_admitted :
    m1m2Verdict (lawFrom (.refl 0 none 0 (.pol .pos) (subj 11 6)) [] []) linkReq = .admitted := by
  decide +kernel

/-- A reflection ahead of a reflection ahead that is tracked: `δ` touches the inner one, since that one
judges what `δ` names, and so what the outer one judges. -/
theorem reflectionThrough_refused :
    m1m2Verdict (lawFrom (reflAt0 (reflAt0 (subj 11 6))) [] [reflAt0 (subj 11 6)]) linkReq =
      .circular := by decide +kernel

/-- The same law when only the outer reflection quotes the inner one, which is then no item of
`U(Σ, Q)`. -/
theorem reflectionThrough_admitted :
    m1m2Verdict (lawFrom (reflAt0 (reflAt0 (subj 11 6))) [] []) linkReq = .admitted := by
  decide +kernel

end ULFormal.Pi.Examples
