import ULFormal.Pi.MT5
import ULFormal.Pi.MT9b

/-!
# No introduction above the lower stratum

`Π(Σ)` has no rule that introduces a conditional: a record `(B, +, A → C)` comes from `Σ` (a tracked
item: an observation, a collapse, a recorded theorem) or by an elimination from a larger item that
holds the conditional (`∧E`, `∀E`, Scoped Cut, `∨E`), by downward heredity, or by Cover-Gluing. In
the program stratified by a lower universe `U₀`, an instance whose conclusion lies in `U₀` takes its
premises from `U₀` (`instRules₂`). So a conditional outside `U₀`, a query-level conditional, has no
true record on any boundary (`piOn₂_upper_imp_not_tru`), and the same holds of every item that only
such a conditional could feed: a conjunction with a conjunct of that kind, a polarity flip of one, a
universal with an instance of that kind (`NoIntro`).

The proof is an induction over the derivations of the reduct that defines truth: every true `rec` or
`live` atom is not blocked (`piOn₂_not_blocked`). A rule whose head is blocked has a blocked premise,
family by family. The laws of items 4 and 5 enter in three places.

* `MeetSelf` and `MeetBelow` give reflexivity of `⊑`. A blocked atom on a boundary is blocked from a
  boundary below it, and Scoped Cut takes its conditional on the boundary of the cut's pair.
* `TransOn` carries a blocking boundary up through downward heredity, and with `MeetIn`,
  `MeetBelow` and `Valid` down into a cell of a Cover-Gluing instance: Validity gives a cell that the
  blocking boundary is known to overlap, and the meet lies below both.
* The `∀` generic rule of a constrained universal `∀(x : D ⊓ [δ]) A(x)` has the vacuous alternative
  `Live (B, -, δ(h))`. The blocking of such a universal therefore asks that `δ(h)` be `Live` on the
  blocking boundary, which a true `Live (B, -, δ(h))` above it contradicts (`piOn₂_live_clash`).

Reflection values are data of `Σ` in this translation (`State.reflections`); they are the values of
stage-indexed reflections (`State.ReflItems`), which no blocked item is.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-- Every reflection value of `σ` is the value of a stage-indexed reflection `Refl_k@Σ_t(J)`
(`Item.refl`), as the kernel computes it from its archived stages (`spec/core.md` §1 item 3).
`State.reflections` takes the values as data and does not say so. -/
def State.ReflItems (σ : State N) : Prop :=
  ∀ v ∈ σ.reflections, ∃ lv st b j t, v.2 = Item.refl lv st b j t

/-- Every root of `U(Σ, ∅)`, a tracked item of `Σ` in canonical form, lies in the lower stratum. -/
def RootsIn (σ : State N) (U₀ : List (Item N)) : Prop := ∀ a ∈ roots σ [], a ∈ U₀

theorem rootsIn_univ (σ : State N) : RootsIn σ (univ σ []) := fun _ h => roots_sub_univ σ [] h

theorem RootsIn.tracked {σ : State N} {U₀ : List (Item N)} (h : RootsIn σ U₀) {x : Item N}
    (hx : x ∈ σ.tracked) : x.canon ∈ U₀ :=
  h _ (mem_roots.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)

/-! ## The blocked items -/

/-- `NoIntro A M U₀ m p a`: the record `(B, p, a)` has no introduction on a boundary `B` above `m`.
`a` lies outside `U₀` and is a conditional (`p = +`), a conjunction with a blocked conjunct, a
polarity flip of a blocked item, or a universal with a blocked instance; for a constrained universal
`∀(x : D ⊓ [δ]) A(x)`, the constraint of that instance is `Live` on `m`, so the vacuous alternative of
its `∀` generic rule is shut. -/
inductive NoIntro (A : BoundaryAlgebra N) (M : Interp (PiAtom N)) (U₀ : List (Item N)) (m : N) :
    Pol → Item N → Prop
  | imp {x y : Item N} : Item.imp x y ∉ U₀ → NoIntro A M U₀ m .pos (.imp x y)
  | andL {x y : Item N} : Item.and x y ∉ U₀ → NoIntro A M U₀ m .pos x →
      NoIntro A M U₀ m .pos (.and x y)
  | andR {x y : Item N} : Item.and x y ∉ U₀ → NoIntro A M U₀ m .pos y →
      NoIntro A M U₀ m .pos (.and x y)
  | flip {p : Pol} {x : Item N} : Item.flip x ∉ U₀ → NoIntro A M U₀ m p.opp x →
      NoIntro A M U₀ m p (.flip x)
  | all {d h : N} {body : Item N} : Item.quant .all d body ∉ U₀ → h ∈ A.handles d →
      NoIntro A M U₀ m .pos (body.open h).canon → NoIntro A M U₀ m .pos (.quant .all d body)
  | allC {d h : N} {body δ : Item N} : Item.quantC .all d body δ ∉ U₀ → h ∈ A.handles d →
      NoIntro A M U₀ m .pos (body.open h).canon → M.tru (.live m .pos (δ.open h).canon) →
      NoIntro A M U₀ m .pos (.quantC .all d body δ)

namespace NoIntro

variable {A : BoundaryAlgebra N} {M : Interp (PiAtom N)} {U₀ : List (Item N)} {m : N}

omit [DecidableEq N] in
/-- A blocked item lies outside `U₀`. -/
theorem not_mem {p : Pol} {a : Item N} (h : NoIntro A M U₀ m p a) : a ∉ U₀ := by
  cases h <;> assumption

omit [DecidableEq N] in
theorem inv_flip {p : Pol} {x : Item N} (h : NoIntro A M U₀ m p (.flip x)) :
    NoIntro A M U₀ m p.opp x := by
  cases h with
  | flip _ h => exact h

omit [DecidableEq N] in
theorem inv_and {x y : Item N} (h : NoIntro A M U₀ m .pos (.and x y)) :
    NoIntro A M U₀ m .pos x ∨ NoIntro A M U₀ m .pos y := by
  cases h with
  | andL _ h => exact .inl h
  | andR _ h => exact .inr h

omit [DecidableEq N] in
theorem inv_all {d : N} {body : Item N} (h : NoIntro A M U₀ m .pos (.quant .all d body)) :
    ∃ w ∈ A.handles d, NoIntro A M U₀ m .pos (body.open w).canon := by
  cases h with
  | all _ hw h => exact ⟨_, hw, h⟩

omit [DecidableEq N] in
theorem inv_allC {d : N} {body δ : Item N} (h : NoIntro A M U₀ m .pos (.quantC .all d body δ)) :
    ∃ w ∈ A.handles d, NoIntro A M U₀ m .pos (body.open w).canon ∧
      M.tru (.live m .pos (δ.open w).canon) := by
  cases h with
  | allC _ hw h hδ => exact ⟨_, hw, h, hδ⟩

omit [DecidableEq N] in
theorem not_neg_and {x y : Item N} (h : NoIntro A M U₀ m .neg (.and x y)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_or {p : Pol} {x y : Item N} (h : NoIntro A M U₀ m p (.or x y)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_neg_imp {x y : Item N} (h : NoIntro A M U₀ m .neg (.imp x y)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_neg_quant {k : QKind} {d : N} {body : Item N}
    (h : NoIntro A M U₀ m .neg (.quant k d body)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_ex {p : Pol} {d : N} {body : Item N} (h : NoIntro A M U₀ m p (.quant .ex d body)) :
    False := by
  cases h

omit [DecidableEq N] in
theorem not_neg_quantC {k : QKind} {d : N} {body δ : Item N}
    (h : NoIntro A M U₀ m .neg (.quantC k d body δ)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_exC {p : Pol} {d : N} {body δ : Item N}
    (h : NoIntro A M U₀ m p (.quantC .ex d body δ)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_bot {p : Pol} (h : NoIntro A M U₀ m p .bot) : False := by
  cases h

omit [DecidableEq N] in
theorem not_atom {p : Pol} {rel : N} {roles : List (N × Term N)}
    (h : NoIntro A M U₀ m p (.atom rel roles)) : False := by
  cases h

omit [DecidableEq N] in
theorem not_equiv {p : Pol} {d : N} {l r : Term N} (h : NoIntro A M U₀ m p (.equiv d l r)) :
    False := by
  cases h

omit [DecidableEq N] in
theorem not_refl {p : Pol} {lv : Nat} {st : Option Nat} {b : N} {j : Judgment N} {t : Item N}
    (h : NoIntro A M U₀ m p (.refl lv st b j t)) : False := by
  cases h

end NoIntro

section Model

variable {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}

/-- **Blocking passes down.** Under `TransOn`, an item blocked from `m` is blocked from every
`m' ⊑ m` of `𝔅(Σ)`: the `Live` constraint of a blocked constrained universal passes down by
heredity (`piOn₂_live_down`). -/
theorem NoIntro.down (hM : IsWFM (piOn₂ σ U₀ U) M) (htrans : σ.alg.TransOn) {m m' : N}
    (hm' : m' ∈ σ.alg.bounds) (hr : σ.alg.refines m' m = true) {p : Pol} {a : Item N}
    (h : NoIntro σ.alg M U₀ m p a) : NoIntro σ.alg M U₀ m' p a := by
  induction h with
  | imp hn => exact .imp hn
  | andL hn _ ih => exact .andL hn ih
  | andR hn _ ih => exact .andR hn ih
  | flip hn _ ih => exact .flip hn ih
  | all hn hw _ ih => exact .all hn hw ih
  | allC hn hw _ hδ ih => exact .allC hn hw ih (piOn₂_live_down hM htrans hδ hm' hr)

/-- A `Live (B, -, A)` and a `Live (m, +, A)` on a boundary `m ⊑ B` of `𝔅(Σ)` are not both true when
`⊑` is reflexive: `rec(m, -, A)` is inherited, so `coll(m, A)` and `obs(m, A)` would not be false. -/
theorem piOn₂_live_clash (hM : IsWFM (piOn₂ σ U₀ U) M) (hrefl : σ.alg.ReflOn) {b m : N}
    {a : Item N} (hneg : M.tru (.live b .neg a)) (hpos : M.tru (.live m .pos a))
    (hm : m ∈ σ.alg.bounds) (hmb : σ.alg.refines m b = true) : False := by
  have haU : a ∈ U := (piOn₂_range_of_tru hM hpos).2
  have hrn : ¬ M.fls (.record m .neg a) :=
    piOn₂_record_not_fls_down hM (hM.not_fls_of_tru (piOn₂_tru_record_of_live hM hneg)) hm hmb
  have hrp : ¬ M.fls (.record m .pos a) := hM.not_fls_of_tru (piOn₂_tru_record_of_live hM hpos)
  have hcoll : ¬ M.fls (.coll m a) := by
    refine hM.not_fls_of_rule (piOn₂_coll_mem hm haU) ?_ (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hrp
    · rw [List.mem_singleton.mp hz]
      exact hrn
  have hobs : ¬ M.fls (.obs m a) := by
    refine hM.not_fls_of_rule (piOn₂_obs_mem hm hm (hrefl m hm) haU) ?_
      (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact hcoll
  exact hobs (piOn₂_fls_obs_of_live hM hpos)

end Model

/-- The record `(b, p, a)` is blocked: `a` is blocked from some boundary `m ⊑ b` of `𝔅(Σ)`. -/
def Blocked (A : BoundaryAlgebra N) (M : Interp (PiAtom N)) (U₀ : List (Item N)) (b : N) (p : Pol)
    (a : Item N) : Prop :=
  ∃ m ∈ A.bounds, A.refines m b = true ∧ NoIntro A M U₀ m p a

/-- A `rec` or `live` atom whose record is blocked. -/
def atomBlocked (A : BoundaryAlgebra N) (M : Interp (PiAtom N)) (U₀ : List (Item N)) :
    PiAtom N → Prop
  | .record b p a => Blocked A M U₀ b p a
  | .live b p a => Blocked A M U₀ b p a
  | _ => False

omit [DecidableEq N] in
theorem atomBlocked_recAtom {A : BoundaryAlgebra N} {M : Interp (PiAtom N)} {U₀ : List (Item N)}
    {pr : Prem N} (h : Blocked A M U₀ pr.b pr.p pr.a) : atomBlocked A M U₀ pr.recAtom := by
  cases pr with
  | mk b p a l => cases l <;> exact h

/-! ## Choices -/

omit [Ord N] in
/-- A choice of usable alternatives holds a whole alternative of each requirement
(`choices_sub`). -/
theorem usable_choice {Bs : List N} {U : List (Item N)} {i : Inst N} {ps : List (Prem N)}
    (hps : ps ∈ choices (i.usable Bs U)) {alts : List (List (Prem N))} (halts : alts ∈ i.reqs) :
    ∃ alt ∈ alts, ∀ pr ∈ alt, pr ∈ ps := by
  obtain ⟨alt, halt, hsub⟩ := choices_sub hps _ (List.mem_map.mpr ⟨alts, halts, rfl⟩)
  exact ⟨alt, (List.mem_filter.mp halt).1, hsub⟩

omit [Ord N] in
/-- A choice for an instance of single-premise requirements holds every premise. -/
theorem mem_of_choices_each {Bs : List N} {U : List (Item N)} {b : N} {p : Pol} {a : Item N}
    {prs ps : List (Prem N)} (hps : ps ∈ choices (Inst.usable Bs U ⟨b, p, a, each prs⟩))
    {pr : Prem N} (hpr : pr ∈ prs) : pr ∈ ps := by
  obtain ⟨alt, halt, hsub⟩ := usable_choice hps (alts := [[pr]]) (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  rw [List.mem_singleton.mp halt] at hsub
  exact hsub pr (List.mem_singleton_self _)

/-! ## The instance families -/

section Families

variable {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}

/-- A blocked premise of a choice. -/
abbrev PremBlocked (σ : State N) (M : Interp (PiAtom N)) (U₀ : List (Item N)) (ps : List (Prem N)) :
    Prop :=
  ∃ pr ∈ ps, Blocked σ.alg M U₀ pr.b pr.p pr.a

/-- A parent in `U` of an item outside `U₀` lies outside `U₀`. -/
theorem parent_not_mem (hlow : LowClosed σ U₀ U) {a c : Item N}
    (hc : c ∈ succs σ.alg σ.alg.allHandles a) (hcU : c ∈ U) (hc₀ : c ∉ U₀) : a ∉ U₀ :=
  fun ha => hc₀ (hlow a ha c hc hcU)

/-- An instance whose conclusion is a root of `U(Σ, ∅)` has no blocked conclusion. -/
theorem root_not_blocked (hroots : RootsIn σ U₀) {b : N} {p : Pol} {x : Item N}
    (hx : x ∈ σ.tracked) : ¬ Blocked σ.alg M U₀ b p x.canon := by
  rintro ⟨_, _, _, hn⟩
  exact hn.not_mem (hroots.tracked hx)

omit [DecidableEq N] in
theorem obs_mem_tracked {o : Observation N} (ho : o ∈ σ.observations) : o.item ∈ σ.tracked := by
  unfold State.tracked
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨o, ho, rfl⟩))))))

omit [DecidableEq N] in
theorem incomp_mem_tracked {c : Incompatibility N} (hc : c ∈ σ.incompatibilities) :
    c.left ∈ σ.tracked ∧ c.right ∈ σ.tracked := by
  unfold State.tracked
  simp only [List.mem_append]
  refine ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)))))),
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, hc, ?_⟩))))))⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

omit [DecidableEq N] in
theorem collapse_mem_tracked {c : Collapse N} (hc : c ∈ σ.collapses) :
    c.item ∈ σ.tracked ∧ Item.imp c.item .bot ∈ σ.tracked := by
  unfold State.tracked
  simp only [List.mem_append]
  refine ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, hc, ?_⟩))))),
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)))))⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

omit [DecidableEq N] in
theorem thm_mem_tracked {t : RecordedTheorem N} (ht : t ∈ σ.theorems) : t.item ∈ σ.tracked := by
  unfold State.tracked
  simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_self ..⟩))

/-- Base, Structural, Incompatibility and Theorem instances, and reflection values, have no blocked
conclusion. -/
theorem fact_not_blocked (hroots : RootsIn σ U₀) (hreflI : σ.ReflItems) {i : Inst N}
    (hi : i ∈ baseInsts σ ∨ i ∈ structuralInsts σ ∨ i ∈ incompInsts σ ∨ i ∈ thmInsts σ ∨
      i ∈ reflInsts σ) :
    ¬ Blocked σ.alg M U₀ i.b i.p i.a := by
  rcases hi with hi | hi | hi | hi | hi
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact root_not_blocked hroots (obs_mem_tracked ho)
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      rintro ⟨_, _, _, hn⟩
      exact hn.not_bot
    · obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact root_not_blocked hroots (collapse_mem_tracked hc).2
      · rw [List.mem_singleton.mp hi]
        exact root_not_blocked hroots (collapse_mem_tracked hc).1
  · obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b', _, hi⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact root_not_blocked hroots (incomp_mem_tracked hc).2
    · rw [List.mem_singleton.mp hi]
      exact root_not_blocked hroots (incomp_mem_tracked hc).1
  · obtain ⟨t, ht, _, rfl⟩ := mem_thmInsts.mp hi
    exact root_not_blocked hroots (thm_mem_tracked ht)
  · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    obtain ⟨lv, st, b', j, t, hvt⟩ := hreflI v hv
    rintro ⟨_, _, _, hn⟩
    rw [show v.2.canon = Item.refl lv st b' j t.canon by rw [hvt]; rfl] at hn
    exact hn.not_refl

/-- The `≈` rules conclude `≈` items and relational atoms, which are never blocked. -/
theorem equiv_not_blocked {a : Item N} {i : Inst N} (hi : i ∈ equivInsts σ.alg U a) :
    ¬ Blocked σ.alg M U₀ i.b i.p i.a := by
  rintro ⟨_, _, _, hn⟩
  cases a with
  | equiv d l r =>
    simp only [equivInsts, List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · cases l with
      | fvar h =>
        simp only [Bool.cond_eq_ite] at hi
        split at hi
        · rw [List.mem_singleton.mp hi] at hn
          exact hn.not_equiv
        · cases hi
      | bvar _ => cases hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      exact hn.not_equiv
    · obtain ⟨v, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      exact hn.not_equiv
    · simp only [Bool.cond_eq_ite] at hi
      split at hi
      · cases hi
      · simp only [congruenceInsts] at hi
        obtain ⟨x, _, hi⟩ := List.mem_flatMap.mp hi
        cases x with
        | atom rel roles =>
          simp only [Bool.cond_eq_ite] at hi
          split at hi
          · obtain ⟨rs, _, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
            exact hn.not_atom
          · cases hi
        | _ => cases hi
  | _ => cases hi

/-- Downward heredity: a blocking boundary below the conclusion's boundary lies below the premise's
(`TransOn`). -/
theorem heredity_prem_blocked (htrans : σ.alg.TransOn) {i : Inst N}
    (hi : i ∈ heredityInsts σ.alg U) {ps : List (Prem N)}
    (hps : ps ∈ choices (i.usable σ.alg.bounds U)) (hbl : Blocked σ.alg M U₀ i.b i.p i.a) :
    PremBlocked σ M U₀ ps := by
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨hb'B, hb'b⟩ := List.mem_filter.mp hb'
  simp only [Bool.cond_eq_ite] at hi
  split at hi
  · cases hi
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨m, hm, hmb', hn⟩ := hbl
    exact ⟨R b p a, mem_of_choices_each hps (List.mem_singleton_self _), m, hm,
      htrans m hm b' hb'B b hb hmb' hb'b, hn⟩

/-- Cover-Gluing: Validity gives a cell that the blocking boundary is known to overlap, and the
meet, in `𝔅(Σ)` and below both, blocks the cell's premise. -/
theorem gluing_prem_blocked (hM : IsWFM (piOn₂ σ U₀ U) M) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn) (hvalid : σ.alg.Valid) {i : Inst N}
    (hi : i ∈ gluingInsts σ.alg U) {ps : List (Prem N)}
    (hps : ps ∈ choices (i.usable σ.alg.bounds U)) (hbl : Blocked σ.alg M U₀ i.b i.p i.a) :
    PremBlocked σ M U₀ ps := by
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨cells, hc, hi⟩ := List.mem_flatMap.mp hi
  simp only [Bool.cond_eq_ite] at hi
  split at hi
  · cases hi
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨m, hm, hmb, hn⟩ := hbl
    obtain ⟨c, hcell, m', hm'eq⟩ :=
      hvalid b hb cells (BoundaryAlgebra.allCovers_of_minimal hc) m hm hmb
    obtain ⟨alt, halt, hsub⟩ := usable_choice hps (alts := [[L c p a]])
      (List.mem_map.mpr ⟨c, hcell, rfl⟩)
    rw [List.mem_singleton.mp halt] at hsub
    have hpr := hsub _ (List.mem_singleton_self _)
    have hcB : c ∈ σ.alg.bounds := (inRange_of_mem_choices hps _ hpr).1
    have hm' : m' ∈ σ.alg.bounds := hin m hm c hcB m' hm'eq
    obtain ⟨hm'm, hm'c⟩ := hmeet m hm c hcB m' hm'eq
    exact ⟨L c p a, hpr, m', hm', hm'c, hn.down hM htrans hm' hm'm⟩

omit [DecidableEq N] [Ord N] in
/-- The instances of a quantifier rule of `∃` conclude the quantifier itself. -/
theorem quantInsts_ex_head {b : N} {a : Item N} {closed : Bool}
    {ws : List (Item N × Option (Item N))} {i : Inst N} (hi : i ∈ quantInsts b a .ex closed ws) :
    i.a = a := by
  cases closed <;> simp only [quantInsts, Bool.cond_true, Bool.cond_false] at hi
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi
      rfl
    · cases hi
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi
      rfl
    · rw [List.mem_singleton.mp hi]

/-- The shape rules. A blocked conclusion of an elimination (`∧E`, `∀E`, the flips, Scoped Cut, `∨E`,
the exclusion of an impossible antecedent) has a premise that holds it, which is outside `U₀` by
`LowClosed` and so blocked; a blocked conclusion of an introduction (`∧I`, a flip, `∀` generic) has a
blocked premise or a clash of `Live` constraints. -/
theorem shape_prem_blocked (hM : IsWFM (piOn₂ σ U₀ U) M) (hself : σ.alg.MeetSelf)
    (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow) (hlow : LowClosed σ U₀ U) {a : Item N}
    (haU : a ∈ U) {i : Inst N} (hi : i ∈ shapeInsts σ U a) (ha : i.a ∈ U) {ps : List (Prem N)}
    (hps : ps ∈ choices (i.usable σ.alg.bounds U))
    (hlive : ∀ pr ∈ ps, pr.live = true → M.tru (.live pr.b pr.p pr.a))
    (hbl : Blocked σ.alg M U₀ i.b i.p i.a) :
    PremBlocked σ M U₀ ps := by
  have hrefl := BoundaryAlgebra.reflOn_of_meetSelf hself hmeet
  obtain ⟨m, hm, hmb, hn⟩ := hbl
  cases a with
  | flip x =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, p, _, rfl | rfl⟩ := hi
    · have hn' := hn.inv_flip
      rw [show p.opp.opp = p by cases p <;> rfl] at hn'
      exact ⟨R b p x, mem_of_choices_each hps (List.mem_singleton_self _), m, hm, hmb, hn'⟩
    · have hnot := parent_not_mem hlow (a := .flip x) (List.mem_singleton_self _) ha hn.not_mem
      exact ⟨R b p (.flip x), mem_of_choices_each hps (List.mem_singleton_self _), m, hm, hmb,
        .flip hnot hn⟩
  | and x y =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, rfl | rfl | rfl | rfl | rfl⟩ := hi
    · rcases hn.inv_and with hx | hy
      · exact ⟨L b .pos x, mem_of_choices_each hps (List.mem_cons_self ..), m, hm, hmb, hx⟩
      · exact ⟨L b .pos y, mem_of_choices_each hps (List.mem_cons_of_mem _
          (List.mem_singleton_self _)), m, hm, hmb, hy⟩
    · have hnot := parent_not_mem hlow (a := .and x y) (List.mem_cons_self ..) ha hn.not_mem
      exact ⟨L b .pos (.and x y), mem_of_choices_each hps (List.mem_singleton_self _), m, hm, hmb,
        .andL hnot hn⟩
    · have hnot := parent_not_mem hlow (a := .and x y)
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ha hn.not_mem
      exact ⟨L b .pos (.and x y), mem_of_choices_each hps (List.mem_singleton_self _), m, hm, hmb,
        .andR hnot hn⟩
    · exact hn.not_neg_and.elim
    · exact hn.not_neg_and.elim
  | or x y =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨cells, _, rfl⟩ := List.mem_map.mp hi
        exact hn.not_or.elim
      · rw [List.mem_singleton.mp hi] at hn
        exact hn.not_or.elim
    · simp only [orElimInsts] at hi
      obtain ⟨e, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      have hpr := mem_of_choices_each hps
        (pr := L b .pos (.imp x e)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have himpU := (inRange_of_mem_choices hps _ hpr).2
      have hnot := parent_not_mem hlow (a := .imp x e)
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ha hn.not_mem
      exact ⟨_, hpr, m, hm, hmb, .imp hnot⟩
  | imp x c =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · simp only [cutInsts] at hi
      obtain ⟨b1, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b2, hb2, hi⟩ := List.mem_flatMap.mp hi
      split at hi
      · obtain rfl := List.mem_singleton.mp hi
        have hnot := parent_not_mem hlow (a := .imp x c)
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ha hn.not_mem
        exact ⟨L b2 .pos (.imp x c), mem_of_choices_each hps (List.mem_cons_of_mem _
          (List.mem_singleton_self _)), b2, hb2, hrefl b2 hb2, .imp hnot⟩
      · cases hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hn.not_neg_imp.elim
      · split at hi
        · obtain rfl := List.mem_singleton.mp hi
          have hpr := mem_of_choices_each hps (List.mem_singleton_self (L b .pos (.imp x .bot)))
          have himpU := (inRange_of_mem_choices hps _ hpr).2
          have hnot := parent_not_mem hlow (a := .imp x .bot) (List.mem_cons_self ..) ha
            hn.not_mem
          exact ⟨_, hpr, m, hm, hmb, .imp hnot⟩
        · cases hi
  | quant k d body =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    cases k with
    | ex =>
      rw [quantInsts_ex_head hi] at hn
      exact hn.not_ex.elim
    | all =>
      generalize (memB d σ.closed && !decide (d = σ.alg.bot)) = cl at hi
      simp only [quantInsts] at hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w, hw, hi⟩ := List.mem_flatMap.mp hi
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hw
        rcases List.mem_cons.mp hi with rfl | hi
        · have hnot := parent_not_mem hlow (a := .quant .all d body)
            (List.mem_map.mpr ⟨h, hh, rfl⟩) ha hn.not_mem
          exact ⟨L b .pos (.quant .all d body), mem_of_choices_each hps (List.mem_cons_self ..), m,
            hm, hmb, .all hnot hh hn⟩
        · rw [List.mem_singleton.mp hi] at hn
          exact hn.not_neg_quant.elim
      · cases cl
        · cases hi
        · obtain rfl := List.mem_singleton.mp hi
          obtain ⟨h, hh, hn'⟩ := hn.inv_all
          obtain ⟨alt, halt, hsub⟩ := usable_choice hps (alts := [[L b .pos (body.open h).canon]])
            (List.mem_map.mpr ⟨((body.open h).canon, none), List.mem_map.mpr ⟨h, hh, rfl⟩, rfl⟩)
          rw [List.mem_singleton.mp halt] at hsub
          exact ⟨_, hsub _ (List.mem_singleton_self _), m, hm, hmb, hn'⟩
  | quantC k d body δ =>
    simp only [shapeInsts] at hi
    obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    cases k with
    | ex =>
      rw [quantInsts_ex_head hi] at hn
      exact hn.not_exC.elim
    | all =>
      generalize (memB d σ.closed && !decide (d = σ.alg.bot)) = cl at hi
      simp only [quantInsts] at hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w, hw, hi⟩ := List.mem_flatMap.mp hi
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hw
        rcases List.mem_cons.mp hi with rfl | hi
        · have hnot := parent_not_mem hlow (a := .quantC .all d body δ)
            (List.mem_flatMap.mpr ⟨h, hh, List.mem_cons_self ..⟩) ha hn.not_mem
          have hδ := hlive (L b .pos (δ.open h).canon)
            (mem_of_choices_each hps (List.mem_cons_of_mem _ (List.mem_singleton_self _))) rfl
          exact ⟨L b .pos (.quantC .all d body δ), mem_of_choices_each hps (List.mem_cons_self ..),
            m, hm, hmb, .allC hnot hh hn (piOn₂_live_down hM htrans hδ hm hmb)⟩
        · rw [List.mem_singleton.mp hi] at hn
          exact hn.not_neg_quantC.elim
      · cases cl
        · cases hi
        · obtain rfl := List.mem_singleton.mp hi
          obtain ⟨h, hh, hn', hδm⟩ := hn.inv_allC
          obtain ⟨alt, halt, hsub⟩ := usable_choice hps
            (alts := [[L b .neg (δ.open h).canon],
              [L b .pos (body.open h).canon, L b .pos (δ.open h).canon]])
            (List.mem_map.mpr ⟨((body.open h).canon, some (δ.open h).canon),
              List.mem_map.mpr ⟨h, hh, rfl⟩, rfl⟩)
          rcases List.mem_cons.mp halt with rfl | halt
          · have hneg := hlive _ (hsub _ (List.mem_singleton_self _)) rfl
            exact (piOn₂_live_clash hM hrefl hneg hδm hm hmb).elim
          · rw [List.mem_singleton.mp halt] at hsub
            exact ⟨_, hsub _ (List.mem_cons_self ..), m, hm, hmb, hn'⟩
  | _ => simp [shapeInsts] at hi

end Families

/-! ## No blocked record is true -/

section Main

variable {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}

/-- A rule instance of `Π(Σ)` whose conclusion is blocked has a blocked premise in each choice of
its usable alternatives whose `Live` premises are true. -/
theorem inst_prem_blocked (hM : IsWFM (piOn₂ σ U₀ U) M) (hself : σ.alg.MeetSelf)
    (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn)
    (hvalid : σ.alg.Valid) (hlow : LowClosed σ U₀ U) (hroots : RootsIn σ U₀)
    (hreflI : σ.ReflItems) {i : Inst N} (hi : i ∈ instances σ U) (ha : i.a ∈ U)
    {ps : List (Prem N)} (hps : ps ∈ choices (i.usable σ.alg.bounds U))
    (hlive : ∀ pr ∈ ps, pr.live = true → M.tru (.live pr.b pr.p pr.a))
    (hbl : Blocked σ.alg M U₀ i.b i.p i.a) : PremBlocked σ M U₀ ps := by
  unfold instances at hi
  simp only [List.mem_append, List.mem_flatMap] at hi
  rcases hi with (((((((hi | hi) | hi) | ⟨a, haU, hi⟩) | hi) | ⟨a, _, hi⟩) | hi) | hi) | hi
  · exact (fact_not_blocked hroots hreflI (.inl hi) hbl).elim
  · exact (fact_not_blocked hroots hreflI (.inr (.inl hi)) hbl).elim
  · exact heredity_prem_blocked htrans hi hps hbl
  · exact shape_prem_blocked hM hself htrans hmeet hlow haU hi ha hps hlive hbl
  · exact (fact_not_blocked hroots hreflI (.inr (.inr (.inl hi))) hbl).elim
  · exact (equiv_not_blocked hi hbl).elim
  · exact gluing_prem_blocked hM htrans hmeet hin hvalid hi hps hbl
  · exact (fact_not_blocked hroots hreflI (.inr (.inr (.inr (.inl hi)))) hbl).elim
  · exact (fact_not_blocked hroots hreflI (.inr (.inr (.inr (.inr hi)))) hbl).elim

/-- **No true atom is blocked.** In the program stratified by a lower universe `U₀` closed under
sub-items within `U` and holding the roots of `U(Σ, ∅)`, under the laws `MeetSelf`, `TransOn`,
`MeetBelow`, `MeetIn` and `Valid`, no true `rec` or `live` atom is blocked: the atoms that are
true and not blocked are closed under the rules of the reduct that defines truth. -/
theorem piOn₂_not_blocked (hM : IsWFM (piOn₂ σ U₀ U) M) (hself : σ.alg.MeetSelf)
    (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn)
    (hvalid : σ.alg.Valid) (hlow : LowClosed σ U₀ U) (hroots : RootsIn σ U₀)
    (hreflI : σ.ReflItems) {x : PiAtom N} (hx : M.tru x) : ¬ atomBlocked σ.alg M U₀ x := by
  refine (Derivable.least (S := fun y => M.tru y ∧ ¬ atomBlocked σ.alg M U₀ y) ?_
    (hM.tru_iff_derivable.mp hx)).2
  intro r hr hA ih
  refine ⟨hM.tru_iff_derivable.mpr (.rule r hr hA fun y hy => hM.tru_iff_derivable.mp (ih y hy).1),
    ?_⟩
  rcases mem_piOn.mp (piOn₂_sub hr) with ⟨i, hi, hr'⟩ | hr' | hr'
  · obtain ⟨_, ha, ps, hps, rfl | rfl⟩ := mem_instRules.mp hr'
    · intro hbl
      have hlive : ∀ pr ∈ ps, pr.live = true → M.tru (.live pr.b pr.p pr.a) := fun pr hpr hl => by
        have h := (ih pr.recAtom (List.mem_map.mpr ⟨pr, hpr, rfl⟩)).1
        rwa [Prem.recAtom_of_live hl] at h
      obtain ⟨pr, hpr, hblk⟩ :=
        inst_prem_blocked hM hself htrans hmeet hin hvalid hlow hroots hreflI hi ha hps hlive hbl
      exact (ih pr.recAtom (List.mem_map.mpr ⟨pr, hpr, rfl⟩)).2 (atomBlocked_recAtom hblk)
    · intro hbl
      have hlive : ∀ pr ∈ ps, pr.live = true → M.tru (.live pr.b pr.p pr.a) := fun pr hpr _ =>
        (ih pr.liveAtom (List.mem_map.mpr ⟨pr, hpr, rfl⟩)).1
      obtain ⟨pr, hpr, hblk⟩ :=
        inst_prem_blocked hM hself htrans hmeet hin hvalid hlow hroots hreflI hi ha hps hlive hbl
      exact (ih pr.liveAtom (List.mem_map.mpr ⟨pr, hpr, rfl⟩)).2 hblk
  · obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr'
    exact fun h => h
  · obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr'
    exact fun h => h

/-- **No introduction above the lower stratum.** An item blocked from a boundary `m` of `𝔅(Σ)`
has no true record and no true `live` atom on any boundary `B` with `m ⊑ B`. -/
theorem piOn₂_noIntro_not_tru (hM : IsWFM (piOn₂ σ U₀ U) M) (hself : σ.alg.MeetSelf)
    (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn)
    (hvalid : σ.alg.Valid) (hlow : LowClosed σ U₀ U) (hroots : RootsIn σ U₀)
    (hreflI : σ.ReflItems) {m b : N} {p : Pol} {a : Item N} (hm : m ∈ σ.alg.bounds)
    (hmb : σ.alg.refines m b = true) (hn : NoIntro σ.alg M U₀ m p a) :
    ¬ M.tru (.record b p a) ∧ ¬ M.tru (.live b p a) :=
  ⟨fun h => piOn₂_not_blocked hM hself htrans hmeet hin hvalid hlow hroots hreflI h ⟨m, hm, hmb, hn⟩,
    fun h => piOn₂_not_blocked hM hself htrans hmeet hin hvalid hlow hroots hreflI h
      ⟨m, hm, hmb, hn⟩⟩

/-- **A conditional outside `U₀` has no true record.** No rule of `Π(Σ)` introduces a conditional,
so in the stratified program a conditional outside the lower stratum, a query-level conditional,
has no true `rec(B, +, A → C)` and no true `live(B, +, A → C)` on any boundary. -/
theorem piOn₂_upper_imp_not_tru (hM : IsWFM (piOn₂ σ U₀ U) M) (hself : σ.alg.MeetSelf)
    (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn)
    (hvalid : σ.alg.Valid) (hlow : LowClosed σ U₀ U) (hroots : RootsIn σ U₀)
    (hreflI : σ.ReflItems) {b : N} {x e : Item N} (h : Item.imp x e ∉ U₀) :
    ¬ M.tru (.record b .pos (.imp x e)) ∧ ¬ M.tru (.live b .pos (.imp x e)) := by
  have hrefl := BoundaryAlgebra.reflOn_of_meetSelf hself hmeet
  have hrec : ¬ M.tru (.record b .pos (.imp x e)) := fun ht => by
    have hb := (piOn₂_range_of_tru hM ht).1
    exact (piOn₂_noIntro_not_tru hM hself htrans hmeet hin hvalid hlow hroots hreflI hb
      (hrefl b hb) (.imp h)).1 ht
  exact ⟨hrec, fun ht => hrec (piOn₂_tru_record_of_live hM ht)⟩

end Main

end ULFormal.Pi
