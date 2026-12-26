import ULFormal.Pi.MT7

/-!
# MT-10: standing admissibility of refinements

`spec/metatheory.md` MT-10, for the transitions model of `ULFormal.Pi.Refine`. The standing verdict
of a recorded refinement `r` is `standingRefusal σ r`, the verdict of the admission check on
`σ.unrefine r`, the state with every record of `r`'s request erased (`Refinement.sameRequest`).

* **Transitions as functions** (`Label`). One label per constructor of `Step`, without its premise:
  `Label.apply` is the transition applied as a function, `Label.premise` its guard, and
  `Label.step` and `Step.label` show that the steps are exactly the labels whose premise holds.
  `Label.run` applies a list of labels; `Label.reach_run` gives `Reach` when every premise holds.
* **A record is read by no evaluation** (`pi_refine` of `ULFormal.Pi.MT7`, `pi_unrefine`,
  `standingRefusal_eq`). A refinement tracks nothing, so appending or erasing a record leaves `Π(Σ)`
  as it was for every query, and the standing refusal of a record is the refusal on `σ` itself.
* **Erasure commutes with the other transitions** (`Label.unrefine_apply`), and **a refinement
  commutes with them** (`Label.refine_apply`): no transition other than `refine` reads or writes
  the record of refinements.
* **(1)** (`pi_mt10_admission`). A refinement admitted on a state that records no copy of its
  request stands right after its admission.
* **(2)** (`pi_mt10_run`). After any labels applied as functions, the standing verdict of `r` is
  the verdict of `r` on the state the same labels give with every refinement by `r`'s request
  removed (`Label.eraseRequest`).
* **(3)** (`pi_mt10_order_admitted`, `pi_mt10_order_admitted_refused`,
  `pi_mt10_order_refused_admitted`). The three cases of a transition `t` other than a refinement,
  applied before or after `r`. The conclusions hold of the functions, so the premises on which
  order admits `r` are not needed except to say which state each order reaches.
* **(4)** (`pi_mt10_standing_sound`). A standing verdict of none gives `M1M2Conditions` on the state
  with `r`'s request erased.
* **(5)** (`pi_mt10_permute`). A run ends in the state that its labels other than refinements give,
  with the requests of its refinements appended in their order (`Label.run_split`); so two runs
  with the same labels other than refinements, in the same order, and the same requests, in the
  same order, end in equal states. Lean needs no admission premise here, and reads "where their
  refinements sit" as keeping the relative order of the refinements: the record of refinements is
  a list.
* **Provenance** (`mem_narrowingProvenance`, `narrowingProvenance_complete`). The provenance of a
  narrowed slot lists exactly the recorded refinements whose provisional slot it is, each with its
  standing verdict and its revision obligations (`mem_refinementObligations`); so every standing
  obligation and every revision obligation of a record appears at the record's slot
  (`standing_in_provenance`, `obligation_in_provenance`).

Only `Refinement.sameRequest_self` and `State.noCopy_of_not_mem` read what the request key is.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-! ## Transitions as functions -/

/-- A transition of item 7 named by its data, without its premise: one case per constructor of
`Step`. -/
inductive Label (N : Type) where
  | observe (o : Observation N)
  | retract (i : Nat)
  | withdraw (c : Constraint N)
  | refine (r : Refinement N)
  | constrain (c : Incompatibility N)
  | collapse (c : Collapse N)
  | close (d : N)
  | closeSlot (d : N) (u : Item N)
  | declare (A' : BoundaryAlgebra N)
  | recordTheorem (t : RecordedTheorem N)
  | reflect (vs : List (Pol × Item N)) (ls : List (Lit N × Item N))

/-- The transition applied as a function, with its guard unchecked. -/
def Label.apply : Label N → State N → State N
  | .observe o, σ => σ.observe o
  | .retract i, σ => σ.retract i
  | .withdraw c, σ => σ.withdraw c
  | .refine r, σ => σ.refine r
  | .constrain c, σ => { σ with incompatibilities := σ.incompatibilities ++ [c] }
  | .collapse c, σ => { σ with collapses := σ.collapses ++ [c] }
  | .close d, σ => { σ with closed := σ.closed ++ [d] }
  | .closeSlot d u, σ => { σ with slotClosed := σ.slotClosed ++ [(d, u)] }
  | .declare A', σ => { σ with alg := A' }
  | .recordTheorem t, σ => { σ with theorems := σ.theorems ++ [t] }
  | .reflect vs ls, σ => { σ with reflections := vs, reflectionLinks := ls }

/-- Whether the label is a refinement. -/
def Label.isRefine : Label N → Bool
  | .refine _ => true
  | _ => false

/-- The request of a refinement label. -/
def Label.request? : Label N → Option (Refinement N)
  | .refine r => some r
  | _ => none

/-- The labels applied in turn, from the first. -/
def Label.run (ls : List (Label N)) (σ : State N) : State N :=
  ls.foldl (fun σ l => l.apply σ) σ

/-- The requests of the refinement labels, in their order. -/
def Label.requests (ls : List (Label N)) : List (Refinement N) :=
  ls.filterMap Label.request?

/-- The records `rs` appended to the record of refinements. -/
def State.refineAll (σ : State N) (rs : List (Refinement N)) : State N :=
  { σ with refinements := σ.refinements ++ rs }

section Functions

/-- A label other than a refinement keeps the record of refinements. -/
theorem Label.refinements_apply {l : Label N} (hl : l.isRefine = false) (σ : State N) :
    (l.apply σ).refinements = σ.refinements := by
  cases l with
  | withdraw c => cases c <;> rfl
  | refine _ => cases hl
  | _ => rfl

/-- **A refinement commutes with every other transition** (applied as functions). -/
theorem Label.refine_apply {l : Label N} (hl : l.isRefine = false) (σ : State N)
    (r : Refinement N) : l.apply (σ.refine r) = (l.apply σ).refine r := by
  cases l with
  | withdraw c => cases c <;> rfl
  | refine _ => cases hl
  | _ => rfl

/-- A run of labels other than refinements commutes with a refinement. -/
theorem Label.run_refine {ls : List (Label N)} (hls : ∀ l ∈ ls, l.isRefine = false)
    (σ : State N) (r : Refinement N) : Label.run ls (σ.refine r) = (Label.run ls σ).refine r := by
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih =>
    show Label.run ls (l.apply (σ.refine r)) = (Label.run ls (l.apply σ)).refine r
    rw [Label.refine_apply (hls l (List.mem_cons_self ..)) σ r]
    exact ih (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')) (l.apply σ)

theorem State.refineAll_nil (σ : State N) : σ.refineAll [] = σ := by
  show ({ σ with refinements := σ.refinements ++ [] } : State N) = σ
  rw [List.append_nil]

theorem State.refineAll_refine (σ : State N) (r : Refinement N) (rs : List (Refinement N)) :
    (σ.refine r).refineAll rs = σ.refineAll (r :: rs) := by
  show ({ σ with refinements := (σ.refinements ++ [r]) ++ rs } : State N) =
    { σ with refinements := σ.refinements ++ r :: rs }
  rw [List.append_assoc, List.singleton_append]

/-- **A run is its labels other than refinements, then its requests in their order.** -/
theorem Label.run_split (ls : List (Label N)) (σ : State N) :
    Label.run ls σ = (Label.run (ls.filter fun l => !l.isRefine) σ).refineAll (Label.requests ls) := by
  induction ls generalizing σ with
  | nil => exact (State.refineAll_nil σ).symm
  | cons l ls ih =>
    cases hl : l.isRefine with
    | true =>
      cases l with
      | refine r =>
        rw [List.filter_cons_of_neg (by rw [hl]; decide)]
        show Label.run ls (σ.refine r) = _
        rw [ih (σ.refine r), Label.run_refine (fun l' hl' => by
          have := (List.mem_filter.mp hl').2
          revert this; cases l'.isRefine <;> decide) σ r, State.refineAll_refine]
        rfl
      | _ => cases hl
    | false =>
      rw [List.filter_cons_of_pos (by rw [hl]; decide)]
      have hq : Label.requests (l :: ls) = Label.requests ls := by
        cases l with
        | refine _ => cases hl
        | _ => rfl
      rw [hq]
      exact ih (l.apply σ)

/-- **MT-10 (5).** Two runs with the same labels other than refinements, in the same order, and the
same requests, in the same order, end in the same state. -/
theorem pi_mt10_permute {ls ls' : List (Label N)}
    (h₁ : (ls.filter fun l => !l.isRefine) = ls'.filter fun l => !l.isRefine)
    (h₂ : Label.requests ls = Label.requests ls') (σ : State N) :
    Label.run ls σ = Label.run ls' σ := by
  rw [Label.run_split ls, Label.run_split ls', h₁, h₂]

end Functions

section Guards

variable [DecidableEq N] [Ord N]

/-- The guard of the transition: the admission check of a refinement, and the growth of the
boundary algebra of a `Declare`; the other transitions have none in the model. -/
def Label.premise : Label N → State N → Prop
  | .refine r, σ => m1m2 σ r = true
  | .declare A', σ => σ.alg.Grows A'
  | _, _ => True

/-- A label whose premise holds is a step. -/
theorem Label.step {l : Label N} {σ : State N} (h : l.premise σ) : Step σ (l.apply σ) := by
  cases l with
  | observe o => exact .observe σ o
  | retract i => exact .retract σ i
  | withdraw c => exact .withdraw σ c
  | refine r => exact .refine σ r h
  | constrain c => exact .constrain σ c
  | collapse c => exact .collapse σ c
  | close d => exact .close σ d
  | closeSlot d u => exact .closeSlot σ d u
  | declare A' => exact .declare σ A' h
  | recordTheorem t => exact .recordTheorem σ t
  | reflect vs ls => exact .reflect σ vs ls

/-- Every step is a label whose premise holds. -/
theorem Step.label {σ σ' : State N} (h : Step σ σ') : ∃ l : Label N, l.premise σ ∧ l.apply σ = σ' := by
  cases h with
  | observe o => exact ⟨.observe o, trivial, rfl⟩
  | retract i => exact ⟨.retract i, trivial, rfl⟩
  | withdraw c => exact ⟨.withdraw c, trivial, rfl⟩
  | refine r h => exact ⟨.refine r, h, rfl⟩
  | constrain c => exact ⟨.constrain c, trivial, rfl⟩
  | collapse c => exact ⟨.collapse c, trivial, rfl⟩
  | close d => exact ⟨.close d, trivial, rfl⟩
  | closeSlot d u => exact ⟨.closeSlot d u, trivial, rfl⟩
  | declare A' h => exact ⟨.declare A', h, rfl⟩
  | recordTheorem t => exact ⟨.recordTheorem t, trivial, rfl⟩
  | reflect vs ls => exact ⟨.reflect vs ls, trivial, rfl⟩

/-- Every premise of a run holds, each on the state its label starts from. -/
def Label.Admits : List (Label N) → State N → Prop
  | [], _ => True
  | l :: ls, σ => l.premise σ ∧ Label.Admits ls (l.apply σ)

theorem Reach.head {σ σ' σ'' : State N} (h : Step σ σ') (hr : Reach σ' σ'') : Reach σ σ'' := by
  induction hr with
  | refl => exact .tail (.refl _) h
  | tail _ hs ih => exact .tail ih hs

/-- A run whose every premise holds reaches its end state. -/
theorem Label.reach_run {ls : List (Label N)} {σ : State N} (h : Label.Admits ls σ) :
    Reach σ (Label.run ls σ) := by
  induction ls generalizing σ with
  | nil => exact .refl σ
  | cons l ls ih => exact Reach.head (Label.step h.1) (ih h.2)

end Guards

/-! ## Erasing a request -/

section Erase

variable [DecidableEq N]

/-- A request is the same as itself. With `State.noCopy_of_not_mem`, the only fact about the
request key that the proofs use. -/
theorem Refinement.sameRequest_self (r : Refinement N) : r.sameRequest r = true :=
  decide_eq_true rfl

/-- `σ` records no copy of the request of `r`. -/
def State.NoCopy (σ : State N) (r : Refinement N) : Prop :=
  ∀ r' ∈ σ.refinements, r'.sameRequest r = false

theorem State.noCopy_of_not_mem {σ : State N} {r : Refinement N} (h : r ∉ σ.refinements) :
    σ.NoCopy r :=
  fun _ hr' => decide_eq_false fun he => h (he ▸ hr')

/-- Erasing a request from a state that records no copy of it changes nothing. -/
theorem State.unrefine_of_noCopy {σ : State N} {r : Refinement N} (h : σ.NoCopy r) :
    σ.unrefine r = σ := by
  have hf : (σ.refinements.filter fun x => !x.sameRequest r) = σ.refinements :=
    List.filter_eq_self.mpr fun x hx => by
      show (!x.sameRequest r) = true
      rw [h x hx]; rfl
  show ({ σ with refinements := σ.refinements.filter fun x => !x.sameRequest r } : State N) = σ
  rw [hf]

/-- Erasing a request erases a record of the same request. -/
theorem State.unrefine_refine_same {σ : State N} {r r' : Refinement N} (h : r'.sameRequest r = true) :
    (σ.refine r').unrefine r = σ.unrefine r := by
  have hf : ((σ.refinements ++ [r']).filter fun x => !x.sameRequest r) =
      σ.refinements.filter fun x => !x.sameRequest r := by
    rw [List.filter_append, List.filter_cons_of_neg (by show ¬((!r'.sameRequest r) = true); rw [h]; decide),
      List.filter_nil, List.append_nil]
  show ({ σ with refinements := (σ.refinements ++ [r']).filter fun x => !x.sameRequest r } : State N) =
    { σ with refinements := σ.refinements.filter fun x => !x.sameRequest r }
  rw [hf]

/-- Erasing a request keeps a record of another request. -/
theorem State.unrefine_refine_other {σ : State N} {r r' : Refinement N}
    (h : r'.sameRequest r = false) : (σ.refine r').unrefine r = (σ.unrefine r).refine r' := by
  have hf : ((σ.refinements ++ [r']).filter fun x => !x.sameRequest r) =
      (σ.refinements.filter fun x => !x.sameRequest r) ++ [r'] := by
    rw [List.filter_append, List.filter_cons_of_pos (by show (!r'.sameRequest r) = true; rw [h]; rfl),
      List.filter_nil]
  show ({ σ with refinements := (σ.refinements ++ [r']).filter fun x => !x.sameRequest r } : State N) =
    { σ with refinements := (σ.refinements.filter fun x => !x.sameRequest r) ++ [r'] }
  rw [hf]

/-- **Erasure commutes with every transition other than a refinement** (applied as functions). -/
theorem Label.unrefine_apply {l : Label N} (hl : l.isRefine = false) (σ : State N)
    (r : Refinement N) : (l.apply σ).unrefine r = l.apply (σ.unrefine r) := by
  cases l with
  | withdraw c => cases c <;> rfl
  | refine _ => cases hl
  | _ => rfl

/-- A label other than a refinement keeps a state free of copies of `r`. -/
theorem State.NoCopy.apply {σ : State N} {r : Refinement N} (h : σ.NoCopy r) {l : Label N}
    (hl : l.isRefine = false) : (l.apply σ).NoCopy r := by
  intro r' hr'
  rw [Label.refinements_apply hl] at hr'
  exact h r' hr'

/-- Whether a label survives the erasure of `r`'s request: every label but a refinement by it. -/
def Label.keeps (r : Refinement N) : Label N → Bool
  | .refine r' => !r'.sameRequest r
  | _ => true

/-- The labels with every refinement by `r`'s request removed. -/
def Label.eraseRequest (r : Refinement N) (ls : List (Label N)) : List (Label N) :=
  ls.filter (Label.keeps r)

theorem Label.unrefine_apply_of_keeps {l : Label N} {r : Refinement N} (hk : l.keeps r = true)
    (σ : State N) : (l.apply σ).unrefine r = l.apply (σ.unrefine r) := by
  cases l with
  | refine r' =>
    have h : r'.sameRequest r = false := by
      revert hk; show (!r'.sameRequest r) = true → _; cases r'.sameRequest r <;> decide
    exact State.unrefine_refine_other h
  | _ => exact Label.unrefine_apply rfl σ r

theorem Label.unrefine_apply_of_drops {l : Label N} {r : Refinement N} (hk : l.keeps r = false)
    (σ : State N) : (l.apply σ).unrefine r = σ.unrefine r := by
  cases l with
  | refine r' =>
    have h : r'.sameRequest r = true := by
      revert hk; show (!r'.sameRequest r) = false → _; cases r'.sameRequest r <;> decide
    exact State.unrefine_refine_same h
  | _ => cases hk

/-- Erasing a request after a run is running the labels without its refinements on the state with
the request erased. -/
theorem Label.unrefine_run (r : Refinement N) (ls : List (Label N)) (σ : State N) :
    (Label.run ls σ).unrefine r = Label.run (Label.eraseRequest r ls) (σ.unrefine r) := by
  induction ls generalizing σ with
  | nil => rfl
  | cons l ls ih =>
    show (Label.run ls (l.apply σ)).unrefine r = _
    cases hk : l.keeps r with
    | true =>
      rw [Label.eraseRequest, List.filter_cons_of_pos hk, ih (l.apply σ),
        Label.unrefine_apply_of_keeps hk]
      rfl
    | false =>
      rw [Label.eraseRequest, List.filter_cons_of_neg (by rw [hk]; decide), ih (l.apply σ),
        Label.unrefine_apply_of_drops hk]
      rfl

end Erase

/-! ## The claims of MT-10 -/

section Claims

variable [DecidableEq N] [Ord N]

/-- A verdict other than admission comes from a refusal with that verdict. -/
theorem m1m2Refusal_of_verdict {σ : State N} {r : Refinement N} {v : Verdict}
    (h : m1m2Verdict σ r = v) (hv : v ≠ .admitted) :
    ∃ c, m1m2Refusal σ r = some c ∧ c.verdict = v := by
  unfold m1m2Verdict at h
  cases hc : m1m2Refusal σ r with
  | none => rw [hc] at h; exact absurd h.symm hv
  | some c => rw [hc] at h; exact ⟨c, rfl, h⟩

/-- Erasing the records of a request leaves `Π(Σ)` as it was, for every query. -/
theorem pi_unrefine (σ : State N) (r : Refinement N) (Q : List (Item N)) :
    pi (σ.unrefine r) Q = pi σ Q := rfl

/-- **The standing refusal is the refusal on `σ` itself**: `Refusal(Σ ∖ r, r) = Refusal(Σ, r)`. No
evaluation reads a record, so none counts for or against another. -/
theorem standingRefusal_eq (σ : State N) (r : Refinement N) :
    standingRefusal σ r = m1m2Refusal σ r := rfl

/-- A second record of the same request leaves the standing verdict as it was. -/
theorem standingRefusal_refine_same {σ : State N} {r r' : Refinement N} (h : r'.sameRequest r = true) :
    standingRefusal (σ.refine r') r = standingRefusal σ r := by
  unfold standingRefusal
  rw [State.unrefine_refine_same h]

/-- **MT-10 (1).** A refinement admitted on a state that records no copy of its request stands right
after its admission. -/
theorem pi_mt10_admission {σ : State N} {r : Refinement N} (hn : σ.NoCopy r) (h : m1m2 σ r = true) :
    standingRefusal (σ.refine r) r = none := by
  rw [standingRefusal_refine_same (Refinement.sameRequest_self r)]
  unfold standingRefusal
  rw [State.unrefine_of_noCopy hn]
  exact Option.isNone_iff_eq_none.mp h

/-- **MT-10 (2).** After any labels applied as functions from a state that records no copy of `r`,
the standing verdict of `r` is the verdict of `r` requested last on the state that the same labels
give with every refinement by `r`'s request removed. -/
theorem pi_mt10_run {σ : State N} {r : Refinement N} (hn : σ.NoCopy r) (ls : List (Label N)) :
    standingRefusal (Label.run ls σ) r = m1m2Refusal (Label.run (Label.eraseRequest r ls) σ) r := by
  unfold standingRefusal
  rw [Label.unrefine_run, State.unrefine_of_noCopy hn]

omit [DecidableEq N] [Ord N] in
/-- **MT-10 (3), admitted in both orders**: the two states are equal. -/
theorem pi_mt10_order_admitted {t : Label N} (ht : t.isRefine = false) (σ : State N)
    (r : Refinement N) : t.apply (σ.refine r) = (t.apply σ).refine r :=
  Label.refine_apply ht σ r

/-- **MT-10 (3), admitted first and refused after with `c`**: with `r` admitted first, the state
with `r` erased is the state with `t` first, and the standing verdict of `r` is `c`. -/
theorem pi_mt10_order_admitted_refused {σ : State N} {r : Refinement N} {t : Label N}
    {c : Refusal N} (hn : σ.NoCopy r) (ht : t.isRefine = false)
    (hc : m1m2Refusal (t.apply σ) r = some c) :
    (t.apply (σ.refine r)).unrefine r = t.apply σ ∧
      standingRefusal (t.apply (σ.refine r)) r = some c := by
  have he : (t.apply (σ.refine r)).unrefine r = t.apply σ := by
    rw [Label.unrefine_apply ht, State.unrefine_refine_same (Refinement.sameRequest_self r),
      State.unrefine_of_noCopy hn]
  refine ⟨he, ?_⟩
  unfold standingRefusal
  rw [he, hc]

omit [Ord N] in
/-- **MT-10 (3), refused first and admitted after**: the state with `t` first is the state with `r`
first and `r`'s record added; erasing the record gives the state with `r` first back, and the two
track the same items. -/
theorem pi_mt10_order_refused_admitted {σ : State N} {r : Refinement N} {t : Label N}
    (hn : σ.NoCopy r) (ht : t.isRefine = false) :
    ((t.apply σ).refine r).unrefine r = t.apply σ ∧
      ((t.apply σ).refine r).tracked = (t.apply σ).tracked := by
  refine ⟨?_, rfl⟩
  rw [State.unrefine_refine_same (Refinement.sameRequest_self r),
    State.unrefine_of_noCopy (hn.apply ht)]

/-- **MT-10 (4).** A standing verdict of none gives the conditions of M1 and M2 on the state with
`r`'s request erased. -/
theorem pi_mt10_standing_sound {σ : State N} {r : Refinement N} (h : standingRefusal σ r = none) :
    M1M2Conditions (σ.unrefine r) r := by
  apply m1m2_sound
  unfold standingRefusal at h
  unfold m1m2
  rw [h]
  rfl

end Claims

/-! ## Provenance of a narrowed slot -/

section Provenance

variable [DecidableEq N] [Ord N]

/-- The revision obligations of the record `r` in `σ`, the handles `v ∈ Dom(B')` whose `δ(v)` is
`Live -` on `B`, with the query set of M1(iv) (the third component of a provenance entry). -/
def State.owed (σ : State N) (r : Refinement N) : List N :=
  match evalPi σ (r.bindQuery σ.alg) with
  | .error _ => []
  | .ok P => r.owedIn (wfs P) σ.alg

theorem mem_refinementObligations {σ : State N} {r : Refinement N} {v : N} :
    (r, v) ∈ refinementObligations σ ↔ r ∈ σ.refinements ∧ v ∈ σ.owed r := by
  unfold refinementObligations State.owed
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r', hr', hm⟩
    cases hP : evalPi σ (r'.bindQuery σ.alg) with
    | error _ => rw [hP] at hm; exact nomatch hm
    | ok P =>
      rw [hP] at hm
      dsimp only at hm
      obtain ⟨v', hv', he⟩ := List.mem_map.mp hm
      cases he
      rw [hP]
      exact ⟨hr', hv'⟩
  · rintro ⟨hr, hv⟩
    refine ⟨r, hr, ?_⟩
    cases hP : evalPi σ (r.bindQuery σ.alg) with
    | error _ => rw [hP] at hv; exact nomatch hv
    | ok P =>
      rw [hP] at hv
      dsimp only at hv ⊢
      exact List.mem_map.mpr ⟨v, hv, rfl⟩

theorem mem_standingObligations {σ : State N} {r : Refinement N} {c : Refusal N} :
    (r, c) ∈ standingObligations σ ↔ r ∈ σ.refinements ∧ standingRefusal σ r = some c := by
  unfold standingObligations
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r', hr', he⟩
    cases hs : standingRefusal σ r' with
    | none => rw [hs] at he; cases he
    | some c' =>
      rw [hs] at he
      cases he
      exact ⟨hr', hs⟩
  · rintro ⟨hr, hs⟩
    exact ⟨r, hr, by rw [hs]; rfl⟩

theorem narrowingProvenance_eq (σ : State N) (b : N) (a : Item N) :
    narrowingProvenance σ b a =
      (σ.refinements.filter fun r =>
        decide (r.provSlot.1 = b) && decide (r.provSlot.2.canon = a.canon)).map
          fun r => (r, standingRefusal σ r, σ.owed r) := rfl

/-- **The provenance of a narrowed slot** lists exactly the recorded refinements whose provisional
slot it is, each with its standing verdict and its revision obligations. -/
theorem mem_narrowingProvenance {σ : State N} {b : N} {a : Item N} {r : Refinement N}
    {c : Option (Refusal N)} {vs : List N} :
    (r, c, vs) ∈ narrowingProvenance σ b a ↔
      r ∈ σ.refinements ∧ r.provSlot.1 = b ∧ r.provSlot.2.canon = a.canon ∧
        c = standingRefusal σ r ∧ vs = σ.owed r := by
  rw [narrowingProvenance_eq, List.mem_map]
  constructor
  · rintro ⟨r', hr', he⟩
    cases he
    obtain ⟨hr, hs⟩ := List.mem_filter.mp hr'
    obtain ⟨hb, ha⟩ := bool_and_eq_true hs
    exact ⟨hr, of_decide_eq_true hb, of_decide_eq_true ha, rfl, rfl⟩
  · rintro ⟨hr, hb, ha, rfl, rfl⟩
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
    rw [decide_eq_true hb, decide_eq_true ha]
    rfl

/-- Every recorded refinement appears in the provenance of its provisional slot. -/
theorem narrowingProvenance_complete {σ : State N} {r : Refinement N} (hr : r ∈ σ.refinements) :
    (r, standingRefusal σ r, σ.owed r) ∈ narrowingProvenance σ r.provSlot.1 r.provSlot.2 :=
  mem_narrowingProvenance.mpr ⟨hr, rfl, rfl, rfl, rfl⟩

/-- Every standing obligation appears in the provenance of its record's slot. -/
theorem standing_in_provenance {σ : State N} {r : Refinement N} {c : Refusal N}
    (h : (r, c) ∈ standingObligations σ) :
    (r, some c, σ.owed r) ∈ narrowingProvenance σ r.provSlot.1 r.provSlot.2 := by
  obtain ⟨hr, hs⟩ := mem_standingObligations.mp h
  rw [← hs]
  exact narrowingProvenance_complete hr

/-- Every revision obligation appears in the provenance of its record's slot. -/
theorem obligation_in_provenance {σ : State N} {r : Refinement N} {v : N}
    (h : (r, v) ∈ refinementObligations σ) :
    ∃ vs, (r, standingRefusal σ r, vs) ∈ narrowingProvenance σ r.provSlot.1 r.provSlot.2 ∧ v ∈ vs :=
  let ⟨hr, hv⟩ := mem_refinementObligations.mp h
  ⟨σ.owed r, narrowingProvenance_complete hr, hv⟩

end Provenance

end ULFormal.Pi
