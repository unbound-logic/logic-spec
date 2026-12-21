import ULFormal.Pi.Refine
import ULFormal.Pi.MT5

/-!
# MT-7: the `M1 + M2` guarantees of `RefineBoundary`

`spec/metatheory.md` MT-7, for the transitions model of `ULFormal.Pi.Refine`.

* **(1) Non-Erasure** (`pi_mt7_non_erasure`). A base counterexample observation `Observe⁻(B₀, A(w))`
  on `B` or a boundary `B₀` above it, with `w ∈ Dom(D)`, refutes `(B, ∀(x : D) A(x))` once the
  universal is tracked: the Base record, downward heredity and the `∀` counterexample rule give
  `rec(B, -, ∀(x : D) A(x))` by rules with no negative premise, so the atom is true in the
  well-founded model of `Π(Σ)` for every query, and the slot is `Excluded` or in `Collision`
  (`pi_refuted_iff`). An admitted `RefineBoundary` tracks the universal, and every later transition
  keeps it tracked, keeps `B` and `B₀` in `𝔅(Σ)`, `B ⊑ B₀` and `w ∈ Dom(D)` (`Reach.tracked_sub`,
  `Reach.grows`); so the slot stays refuted in every downstream state in which the observation is
  still in force, and only a `Retract` of its position takes it out (`Step.keeps_observation`).
  The proof does not use the admission check: non-erasure is a property of the transitions and of
  the counterexample rule.
* **(2)–(5) by construction** (`m1m2_sound`). Every condition that `m1m2` checks holds, as a
  condition on the well-founded models of `Π(Σ)` with the check's query sets
  (`M1M2Conditions`): the M2 premise, M1(i) as unreachability along the link edges, M1(ii), M1(iii)
  and M1(iv). That `m1m2` decides as the kernel's `refineBoundary` does is tested by
  `test/formal/lean-pi.ts`, not proved.
* **Obligations** (`refinementObligations_iff`, `Reach.refinements_sub`). An admitted refinement
  stays in every downstream state, and `(r, v)` is an obligation there exactly when `v ∈ Dom(B')`
  carries `Live -δ(v)` on `B`.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-! ## Downstream states -/

namespace BoundaryAlgebra.Grows

theorem refl (A : BoundaryAlgebra N) : A.Grows A :=
  ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem trans {A A' A'' : BoundaryAlgebra N} (h₁ : A.Grows A') (h₂ : A'.Grows A'') : A.Grows A'' :=
  ⟨fun b hb => h₂.bounds b (h₁.bounds b hb), fun b h hh => h₂.handles b h (h₁.handles b h hh),
    fun b b' hr => h₂.refines b b' (h₁.refines b b' hr)⟩

end BoundaryAlgebra.Grows

/-- A state whose observations, constraints, past items, recorded theorems and admitted
refinements include those of `σ`, over domains that include those of `σ`, tracks every item `σ`
tracks. -/
theorem State.tracked_sub [Ord N] {σ σ' : State N}
    (ho : ∀ o ∈ σ.observations, o ∈ σ'.observations)
    (hi : ∀ c ∈ σ.incompatibilities, c ∈ σ'.incompatibilities)
    (hc : ∀ c ∈ σ.collapses, c ∈ σ'.collapses) (hh : ∀ x ∈ σ.history, x ∈ σ'.history)
    (ht : ∀ t ∈ σ.theorems, t ∈ σ'.theorems)
    (hr : ∀ r ∈ σ.refinements, r ∈ σ'.refinements)
    (hA : ∀ b, ∀ h ∈ σ.alg.handles b, h ∈ σ'.alg.handles b) : ∀ x ∈ σ.tracked, x ∈ σ'.tracked := by
  intro x hx
  rw [State.mem_tracked] at hx ⊢
  rcases hx with h | h | h | h | h | h | h
  · obtain ⟨o, ho', rfl⟩ := List.mem_map.mp h
    exact Or.inl (List.mem_map.mpr ⟨o, ho o ho', rfl⟩)
  · obtain ⟨c, hc', hx⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨c, hi c hc', hx⟩))
  · obtain ⟨c, hc', hx⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨c, hc c hc', hx⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hh x h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · obtain ⟨t, ht', hx⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht t ht', hx⟩))))))
  · obtain ⟨r, hr', hx⟩ := List.mem_flatMap.mp h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (List.mem_flatMap.mpr ⟨r, hr r hr', ?_⟩))))))
    unfold Refinement.tracks at hx ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hA _ v hv, rfl⟩)

section Steps

variable [DecidableEq N] [Ord N]

/-- Every transition only grows `𝔅(Σ)`, the domains and `⊑`. -/
theorem Step.grows {σ σ' : State N} (h : Step σ σ') : σ.alg.Grows σ'.alg := by
  cases h with
  | withdraw c => cases c <;> exact ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  | declare A' hg => exact hg
  | _ => exact ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- Every transition keeps every tracked item tracked (reading-past-transition-items and reading-withdrawn-constraints). -/
theorem Step.tracked_sub {σ σ' : State N} (h : Step σ σ') : ∀ x ∈ σ.tracked, x ∈ σ'.tracked := by
  cases h with
  | observe o =>
    exact State.tracked_sub (fun _ h => List.mem_append_left _ h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
  | retract i => exact fun x hx => ((retract_shrinks _ i).tracked x).mpr hx
  | withdraw c => exact fun x hx => ((withdraw_shrinks _ c).tracked x).mpr hx
  | refine r _ =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => List.mem_append_left _ h) (fun _ _ h => h)
  | constrain c =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => List.mem_append_left _ h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
  | collapse c =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => h) (fun _ h => List.mem_append_left _ h)
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ _ h => h)
  | close d => exact fun _ h => h
  | closeSlot d u => exact fun _ h => h
  | declare A' hg =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) hg.handles
  | recordTheorem t =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => List.mem_append_left _ h) (fun _ h => h) (fun _ _ h => h)
  | reflect vs => exact fun _ h => h

/-- **Only a `Retract` removes an observation**, and only the `Retract` of a position that holds
it. -/
theorem Step.keeps_observation {σ σ' : State N} {o : Observation N} (h : Step σ σ')
    (ho : o ∈ σ.observations) :
    o ∈ σ'.observations ∨ ∃ i, σ' = σ.retract i ∧ σ.observations[i]? = some o := by
  cases h with
  | observe o' => exact Or.inl (List.mem_append_left _ ho)
  | retract i =>
    rcases mem_eraseIdx_or (i := i) ho with h | h
    · exact Or.inl h
    · refine Or.inr ⟨i, rfl, ?_⟩
      cases hl : σ.observations[i]? with
      | none => rw [hl] at h; exact absurd h List.not_mem_nil
      | some b => rw [hl] at h; rw [List.mem_singleton.mp h]
  | withdraw c => cases c <;> exact Or.inl ho
  | _ => exact Or.inl ho

/-- **No transition removes an admitted refinement.** -/
theorem Step.refinements_sub {σ σ' : State N} (h : Step σ σ') :
    ∀ r ∈ σ.refinements, r ∈ σ'.refinements := by
  cases h with
  | refine r _ => exact fun _ h => List.mem_append_left _ h
  | withdraw c => cases c <;> exact fun _ h => h
  | _ => exact fun _ h => h

theorem Reach.grows {σ σ' : State N} (h : Reach σ σ') : σ.alg.Grows σ'.alg := by
  induction h with
  | refl => exact BoundaryAlgebra.Grows.refl _
  | tail _ hs ih => exact ih.trans hs.grows

theorem Reach.tracked_sub {σ σ' : State N} (h : Reach σ σ') : ∀ x ∈ σ.tracked, x ∈ σ'.tracked := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ hs ih => exact fun x hx => hs.tracked_sub x (ih x hx)

theorem Reach.refinements_sub {σ σ' : State N} (h : Reach σ σ') :
    ∀ r ∈ σ.refinements, r ∈ σ'.refinements := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ hs ih => exact fun r hr => hs.refinements_sub r (ih r hr)

omit [DecidableEq N] in
/-- `RefineBoundary` tracks the universal. -/
theorem State.refine_tracks (σ : State N) (r : Refinement N) : r.universal ∈ (σ.refine r).tracked :=
  State.mem_tracked.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr
    ⟨r, List.mem_append_right _ (List.mem_singleton_self _), List.mem_cons_self ..⟩)))))))

omit [DecidableEq N] [Ord N] in
/-- `RefineBoundary` records the refinement. -/
theorem State.refine_records (σ : State N) (r : Refinement N) : r ∈ (σ.refine r).refinements :=
  List.mem_append_right _ (List.mem_singleton_self _)

end Steps

/-! ## Refuted slots -/

/-- `(b, a)` is refuted in `M` (M2): `Excluded` or in `Collision`, that is, `coll(b, a)` is not
false or `rec(b, -, a)` is true. -/
def Refuted (M : Interp (PiAtom N)) (b : N) (a : Item N) : Prop :=
  ¬ M.fls (.coll b a) ∨ M.tru (.record b .neg a)

section Status

variable [DecidableEq N] [Ord N]

/-- **The status the kernel reports is refuted exactly when the slot is refuted in the
well-founded model.** A slot with both records true has `coll` true, so `Grounded` is never read
off a true `rec(b, -, a)`. -/
theorem pi_refuted_iff {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {b : N} {a : Item N} :
    (statusOf (wfs (pi σ Q)) b a).refuted = true ↔ Refuted M b a := by
  obtain rfl := hM.eq_wfsInterp
  have hW := wfsInterp_isWFM (pi σ Q)
  unfold statusOf Refuted
  cases hc : memB (.coll b a) (wfs (pi σ Q)).2 with
  | true => exact ⟨fun _ => Or.inl fun h => h (memB_iff.mp hc), fun _ => rfl⟩
  | false =>
    have hcf : (wfsInterp (pi σ Q)).fls (.coll b a) := memB_false.mp hc
    cases hp : memB (.record b .pos a) (wfs (pi σ Q)).1 with
    | true =>
      refine ⟨fun h => (nomatch h), fun h => ?_⟩
      rcases h with h | h
      · exact absurd hcf h
      · have hpT : (wfsInterp (pi σ Q)).tru (.record b .pos a) := memB_iff.mp hp
        obtain ⟨hb, ha⟩ := piOn₂_range_of_tru hW hpT
        have hcT : (wfsInterp (pi σ Q)).tru (.coll b a) :=
          hW.tru_of_rule (piOn₂_coll_mem hb ha) (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hpT
            · rw [List.mem_singleton.mp hy]; exact h) (fun _ h => absurd h List.not_mem_nil)
        exact absurd hcf (hW.not_fls_of_tru hcT)
    | false =>
      cases hn : memB (.record b .neg a) (wfs (pi σ Q)).1 with
      | true => exact ⟨fun _ => Or.inr (memB_iff.mp hn), fun _ => rfl⟩
      | false =>
        refine ⟨fun h => (nomatch h), fun h => ?_⟩
        rcases h with h | h
        · exact absurd hcf h
        · exact absurd (memB_iff.mpr h) (by rw [hn]; exact Bool.false_ne_true)

end Status

/-! ## (1) Non-Erasure -/

section NonErasure

variable [DecidableEq N] [Ord N]

theorem mem_instances_of_base {σ : State N} {U : List (Item N)} {i : Inst N}
    (h : i ∈ baseInsts σ) : i ∈ instances σ U := by
  unfold instances
  repeat rw [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))

/-- A tracked item, in canonical form, lies in `U(Σ, Q)` for every `Q`. -/
theorem canon_mem_univ {σ : State N} {x : Item N} (Q : List (Item N)) (hx : x ∈ σ.tracked) :
    x.canon ∈ univ σ Q :=
  roots_sub_univ σ Q (mem_roots.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)

/-- **A base counterexample refutes a tracked universal** (the state-local part of (1)). If
`Observe⁻(B₀, A')` is in force, `B ⊑ B₀`, the universal `∀(x : D) A(x)` is tracked and `A'` is the
instance `A(w)` of some `w ∈ Dom(D)`, then `rec(B, -, ∀(x : D) A(x))` is true in the well-founded
model of `Π(Σ)` for every query: the Base record, downward heredity and the `∀` counterexample rule
derive it with no negative premise. -/
theorem pi_counterexample_refutes {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {o : Observation N} {B d w : N} {body : Item N}
    (hu : Item.quant .all d body ∈ σ.tracked) (ho : o ∈ σ.observations) (hop : o.p = .neg)
    (hB : B ∈ σ.alg.bounds) (hob : o.b ∈ σ.alg.bounds) (href : σ.alg.refines B o.b = true)
    (hw : w ∈ σ.alg.handles d) (hinst : (body.canon.open w).canon = o.item.canon) :
    M.tru (.record B .neg (Item.quant .all d body).canon) := by
  have hot : o.item ∈ σ.tracked := State.mem_tracked.mpr (Or.inl (List.mem_map.mpr ⟨o, ho, rfl⟩))
  have hg : o.item.canon ∈ univ σ Q := canon_mem_univ Q hot
  have hg₀ : o.item.canon ∈ univ σ [] := canon_mem_univ [] hot
  -- The Base record on `B₀`.
  have hbase : M.tru (.record o.b .neg o.item.canon) := by
    have hi : (⟨o.b, o.p, o.item.canon, []⟩ : Inst N) ∈ instances σ (univ σ Q) :=
      mem_instances_of_base (List.mem_map.mpr ⟨o, ho, rfl⟩)
    have hr := (instRules_mem₂ (U₀ := univ σ []) hi hob hg (ps := []) (List.mem_singleton_self _)
      fun _ pr hpr => absurd hpr List.not_mem_nil).1
    have h : M.tru (.record o.b o.p o.item.canon) :=
      hM.tru_of_rule hr (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    rw [hop] at h
    exact h
  -- Downward heredity to `B`.
  have hB' : M.tru (.record B .neg o.item.canon) := by
    cases decEq B o.b with
    | isTrue h => rw [h]; exact hbase
    | isFalse hne =>
      have hi := heredity_mem (U := univ σ Q) (p := .neg) hob hB href hne hg
      have hps := mem_choices_each (Bs := σ.alg.bounds) (U := univ σ Q)
        (ps := [R o.b .neg o.item.canon])
        (fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact Prem.inRange_of hob hg)
      have hr := (instRules_mem₂ (U₀ := univ σ []) hi hB hg hps fun _ pr hpr => by
        rw [List.mem_singleton.mp hpr]; exact hg₀).1
      exact hM.tru_of_rule hr (fun y hy => by rw [List.mem_singleton.mp hy]; exact hbase)
        (fun _ h => absurd h List.not_mem_nil)
  -- The `∀` counterexample rule on `B`.
  have ha : (Item.quant .all d body).canon ∈ univ σ Q := canon_mem_univ Q hu
  have hi : (⟨B, .neg, (Item.quant .all d body).canon, each [R B .neg o.item.canon]⟩ : Inst N) ∈
      instances σ (univ σ Q) := by
    apply mem_instances_of_shape ha
    rw [← hinst]
    show _ ∈ shapeInsts σ (univ σ Q) (Item.quant .all d body.canon)
    unfold shapeInsts
    dsimp only
    refine List.mem_flatMap.mpr ⟨B, hB, ?_⟩
    unfold quantInsts
    dsimp only
    refine List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨((body.canon.open w).canon, none), List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩)
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := univ σ Q) (ps := [R B .neg o.item.canon])
    (fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact Prem.inRange_of hB hg)
  have hr := (instRules_mem₂ (U₀ := univ σ []) hi hB ha hps fun _ pr hpr => by
    rw [List.mem_singleton.mp hpr]; exact hg₀).1
  exact hM.tru_of_rule hr (fun y hy => by rw [List.mem_singleton.mp hy]; exact hB')
    (fun _ h => absurd h List.not_mem_nil)

/-- **MT-7 (1), Non-Erasure.** Let `r` be a refinement whose universal is `∀(x : D) A(x)`, and let
the base observation `o = Observe⁻(B₀, A(w))` be a counterexample on `B` or a boundary above it in
`σ`: `B ⊑ B₀`, both in `𝔅(Σ)`, `w ∈ Dom(D)`. In every state `σ'` downstream of `RefineBoundary` in
`σ`, if `o` is still in force (no `Retract` has removed it, `Step.keeps_observation`), then
`(B, ∀(x : D) A(x))` keeps its `−` record and so is `Excluded` or in `Collision`, for every query.
The admission check plays no part; it is not assumed. -/
theorem pi_mt7_non_erasure {σ σ' : State N} {r : Refinement N} {o : Observation N} {B d w : N}
    {body : Item N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hu : r.universal = .quant .all d body) (hop : o.p = .neg)
    (hB : B ∈ σ.alg.bounds) (hob : o.b ∈ σ.alg.bounds) (href : σ.alg.refines B o.b = true)
    (hw : w ∈ σ.alg.handles d) (hinst : (body.canon.open w).canon = o.item.canon)
    (hreach : Reach (σ.refine r) σ') (hkeep : o ∈ σ'.observations) (hM : IsWFM (pi σ' Q) M) :
    M.tru (.record B .neg r.universal.canon) ∧
      (statusOf (wfs (pi σ' Q)) B r.universal.canon).refuted = true := by
  have hg : σ.alg.Grows σ'.alg := hreach.grows
  have ht := hreach.tracked_sub _ (State.refine_tracks σ r)
  rw [hu] at ht ⊢
  have h := pi_counterexample_refutes hM ht hkeep hop (hg.bounds _ hB) (hg.bounds _ hob)
    (hg.refines _ _ href) (hg.handles _ _ hw) hinst
  exact ⟨h, (pi_refuted_iff hM).mpr (Or.inr h)⟩

end NonErasure

/-! ## Obligations -/

section Obligations

variable [DecidableEq N] [Ord N]

/-- **The revision obligations** (item 7, M1(iv)): `(r, v)` is an obligation exactly when `r` is
an admitted refinement, `v ∈ Dom(B')` and `δ(v)` is `Live -` on `B` in the well-founded model of
`Π(Σ)`. With `Reach.refinements_sub`, an admitted refinement is checked in every downstream
state. -/
theorem refinementObligations_iff {σ : State N} {P : Program (PiAtom N)} (hP : evalPi σ [] = .ok P)
    {M : Interp (PiAtom N)} (hM : IsWFM (pi σ []) M) {r : Refinement N} {v : N} :
    (r, v) ∈ refinementObligations σ ↔
      r ∈ σ.refinements ∧ v ∈ σ.alg.handles r.dst ∧ M.tru (.live r.src .neg (r.inst v)) := by
  obtain rfl := evalPi_ok hP
  obtain rfl := hM.eq_wfsInterp
  unfold refinementObligations
  rw [hP]
  dsimp only
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r', hr', hm⟩
    obtain ⟨v', hv', he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨hv, hl⟩ := List.mem_filter.mp hv'
    exact ⟨hr', hv, memB_iff.mp hl⟩
  · rintro ⟨hr, hv, hl⟩
    exact ⟨r, hr, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, memB_iff.mpr hl⟩, rfl⟩⟩

end Obligations

/-! ## Reading the check -/

section Reading

theorem cond_some_eq_none {α : Type} {c : Bool} {a : α} {y : Option α}
    (h : (bif c then some a else y) = none) : c = false ∧ y = none := by
  cases c with
  | false => exact ⟨rfl, h⟩
  | true => exact nomatch h

theorem cond_none_eq_none {α : Type} {c : Bool} {y : Option α}
    (h : (bif c then none else y) = none) : c = true ∨ y = none := by
  cases c with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

theorem cond_none_some_eq_none {α : Type} {c : Bool} {a : α}
    (h : (bif c then none else some a) = none) : c = true := by
  cases c with
  | false => exact nomatch h
  | true => rfl

theorem orElse_eq_none {α : Type} {x : Option α} {f : Unit → Option α}
    (h : x.orElse f = none) : x = none ∧ f () = none := by
  cases x with
  | none => exact ⟨rfl, h⟩
  | some a => exact nomatch h

theorem bool_or_eq_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact nomatch h

theorem bool_and_eq_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact nomatch h

theorem bool_not_eq_false {a : Bool} (h : (!a) = false) : a = true := by
  cases a <;> first | rfl | exact nomatch h

theorem bool_not_eq_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a <;> first | rfl | exact nomatch h

theorem forall_of_any_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.any p = false → ∀ x ∈ l, p x = false
  | [], _, x, hx => absurd hx List.not_mem_nil
  | y :: t, h, x, hx => by
    rw [List.any_cons] at h
    obtain ⟨hy, ht⟩ := bool_or_eq_false h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact forall_of_any_false ht x hx

theorem exists_of_any_true {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.any p = true → ∃ x ∈ l, p x = true
  | [], h => nomatch h
  | y :: t, h => by
    rw [List.any_cons] at h
    cases hy : p y with
    | true => exact ⟨y, List.mem_cons_self .., hy⟩
    | false =>
      rw [hy, Bool.false_or] at h
      obtain ⟨x, hx, hpx⟩ := exists_of_any_true h
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

theorem any_of_mem {α : Type} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l → p x = true → l.any p = true
  | [], _, hx, _ => absurd hx List.not_mem_nil
  | y :: t, x, hx, hp => by
    rw [List.any_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hp]; rfl
    · rw [any_of_mem hx hp, Bool.or_true]

theorem exists_of_all_false {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => nomatch h
  | y :: t, h => by
    rw [List.all_cons] at h
    cases hy : p y with
    | false => exact ⟨y, List.mem_cons_self .., hy⟩
    | true =>
      rw [hy, Bool.true_and] at h
      obtain ⟨x, hx, hpx⟩ := exists_of_all_false h
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

theorem forall_of_findSome?_none {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.findSome? f = none → ∀ x ∈ l, f x = none
  | [], _, x, hx => absurd hx List.not_mem_nil
  | y :: t, h, x, hx => by
    unfold List.findSome? at h
    cases hy : f y with
    | some b => rw [hy] at h; exact nomatch h
    | none =>
      rw [hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact forall_of_findSome?_none h x hx

theorem mem_pairsOf {α : Type} {xs ys : List α} {a b : α} (ha : a ∈ xs) (hb : b ∈ ys) :
    (a, b) ∈ pairsOf xs ys :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

end Reading

/-! ## (2)–(5): the conditions the check admits on -/

/-- The literals reachable from a member of `S` along the edge relation `E`. -/
inductive LinkReach (E : Lit N → Lit N → Prop) (S : List (Lit N)) : Lit N → Prop where
  | base {l : Lit N} : l ∈ S → LinkReach E S l
  | step {l l' : Lit N} : LinkReach E S l → E l l' → LinkReach E S l'

section Conditions

variable [DecidableEq N] [Ord N]

/-- An edge of M1(i) in the model `M` of `Π(Σ)`: from a literal of one side of an incompatibility
registered on `src` or a boundary above it to the opposite of a literal of the other side; or from
a literal of the antecedent of a conditional of `U(Σ, ∅)` that is `Live +` in `M` on `src` or a
boundary above it to a literal of its consequent. -/
def LinkEdge (σ : State N) (src : N) (M : Interp (PiAtom N)) (l l' : Lit N) : Prop :=
  (∃ c ∈ σ.incompatibilities, σ.alg.refines src c.b = true ∧
      ((l ∈ c.left.lits .pos ∧ ∃ m ∈ c.right.lits .pos, l' = m.neg) ∨
        (l ∈ c.right.lits .pos ∧ ∃ m ∈ c.left.lits .pos, l' = m.neg))) ∨
    ∃ x c : Item N, Item.imp x c ∈ univ σ [] ∧
      (∃ b ∈ σ.alg.bounds, σ.alg.refines src b = true ∧ M.tru (.live b .pos (.imp x c))) ∧
      l ∈ x.lits .pos ∧ l' ∈ c.lits .pos

/-- **The conditions of MT-7 (2)–(5) and the M2 premise**, as `RefineBoundary(B → B')` for the
request `r` meets them in `σ`, read over the well-founded models of `Π(Σ)` with the query sets of
the check: `[u]` for M2 and M1(i), `u` with `δ(s)` and `A(s)` of every surviving `s` for M1(iii)
(`Refinement.probes`), and `u` with `δ(h)` of every `h ∈ Dom(B)` for M1(iv)
(`Refinement.bindQuery`). `B` is `r.src`, `B'` is `r.dst`, `u` is `r.universal`, and `δ(h)` is
`r.inst h`. -/
structure M1M2Conditions (σ : State N) (r : Refinement N) : Prop where
  /-- `B'` is a declared boundary other than `⊥_B` with `B' ⊑ B`, and `B` is declared. -/
  subBoundary : σ.alg.declared r.src = true ∧ σ.alg.declared r.dst = true ∧ r.dst ≠ σ.alg.bot ∧
    σ.alg.refines r.dst r.src = true
  /-- The universal and the criterion name handles of `Dom(⊤_B)` only. -/
  inDomains : ∀ h ∈ r.universal.handles ++ r.criterion.handles, h ∈ σ.alg.allHandles
  /-- The universal and the criterion name boundaries of `𝔅(Σ)` only. -/
  inBounds : ∀ b ∈ r.universal.boundaries ++ r.criterion.boundaries, b ∈ σ.alg.bounds
  /-- The target relation occurs in the universal. -/
  targetOccurs : r.target ∈ r.universal.relations
  /-- Some handle of `Dom(B)` is excised. -/
  excises : ∃ h ∈ σ.alg.handles r.src, h ∉ σ.alg.handles r.dst
  /-- The universal is a `∀` over `B`, constrained or not (`M2-out-of-sort` otherwise). -/
  inSort : (∃ body, r.universal = .quant .all r.src body) ∨
    ∃ body γ, r.universal = .quantC .all r.src body γ
  /-- **M2**: `(B, u)` is `Excluded` or in `Collision`. -/
  refuted : ∀ M, IsWFM (pi σ [r.universal]) M → Refuted M r.src r.universal.canon
  /-- **(2), M1(i)**: `δ` does not name the target relation, and no literal of `δ` reaches `+` the
  target relation along the link edges. -/
  nonCircular : r.target ∉ r.criterion.relations ∧ ∀ M, IsWFM (pi σ [r.universal]) M →
    ¬ LinkReach (LinkEdge σ r.src M) (r.criterion.lits .pos) (.pos, .rel r.target)
  /-- **(3), M1(ii)**: every handle `δ` names lies in `Dom(B)` and is not contingent in `B`. -/
  namesOnly : ∀ h ∈ r.criterion.handles, h ∈ σ.alg.handles r.src ∧ σ.alg.contingent r.src h = false
  /-- **(4), M1(iii)**: when a contingent handle of `Dom(B)` is excised, `Dom(B')` is not empty, no
  surviving handle carries `Live -δ` on `B`, and some surviving `s` whose `(B, A(s))` is not refuted
  carries `Live +δ(s)` on `B`. -/
  excessWitness : (∃ h ∈ σ.alg.handles r.src, σ.alg.contingent r.src h = true ∧
      h ∉ σ.alg.handles r.dst) →
    σ.alg.handles r.dst ≠ [] ∧ ∀ M, IsWFM (pi σ (r.probes σ.alg)) M →
      (∀ s ∈ σ.alg.handles r.src, s ∈ σ.alg.handles r.dst →
        ¬ M.tru (.live r.src .neg (r.inst s))) ∧
      ∃ s ∈ σ.alg.handles r.src, s ∈ σ.alg.handles r.dst ∧
        (∀ a ∈ r.targetInst s, ¬ Refuted M r.src a) ∧ M.tru (.live r.src .pos (r.inst s))
  /-- **(5), M1(iv)**: a handle of `Dom(B)` is kept in `B'` exactly when `δ` of it is not `Live -`
  on `B`. -/
  domainBinding : ∀ M, IsWFM (pi σ (r.bindQuery σ.alg)) M → ∀ h ∈ σ.alg.handles r.src,
    (h ∈ σ.alg.handles r.dst ↔ ¬ M.tru (.live r.src .neg (r.inst h)))

theorem withValues_eq_none {σ : State N} {Q : List (Item N)} {k : PiValues N → Option (Refusal N)}
    (h : withValues σ Q k = none) : ∃ P, evalPi σ Q = .ok P ∧ k (wfs P) = none := by
  unfold withValues at h
  cases he : evalPi σ Q with
  | error e => rw [he] at h; exact nomatch h
  | ok P => rw [he] at h; exact ⟨P, rfl, h⟩

omit [Ord N] in
/-- The sort check passes exactly on a `∀` over `B`, constrained or not. -/
theorem Refinement.inSort_eq_true {r : Refinement N} (h : r.inSort = true) :
    (∃ body, r.universal = .quant .all r.src body) ∨
      ∃ body γ, r.universal = .quantC .all r.src body γ := by
  unfold Refinement.inSort at h
  cases hu : r.universal with
  | quant k d body =>
    rw [hu] at h
    cases k with
    | all => exact Or.inl ⟨body, by rw [of_decide_eq_true h]⟩
    | ex => exact nomatch h
  | quantC k d body γ =>
    rw [hu] at h
    cases k with
    | all => exact Or.inr ⟨body, γ, by rw [of_decide_eq_true h]⟩
    | ex => exact nomatch h
  | _ => rw [hu] at h; exact nomatch h

omit [Ord N] in
theorem preRefusal_none {A : BoundaryAlgebra N} {r : Refinement N} (h : preRefusal A r = none) :
    (A.declared r.src = true ∧ A.declared r.dst = true ∧ r.dst ≠ A.bot ∧
        A.refines r.dst r.src = true) ∧
      (∀ h ∈ r.universal.handles ++ r.criterion.handles, h ∈ A.allHandles) ∧
      (∀ b ∈ r.universal.boundaries ++ r.criterion.boundaries, b ∈ A.bounds) ∧
      r.target ∈ r.universal.relations ∧ (∃ h ∈ A.handles r.src, h ∉ A.handles r.dst) ∧
      ((∃ body, r.universal = .quant .all r.src body) ∨
        ∃ body γ, r.universal = .quantC .all r.src body γ) := by
  unfold preRefusal at h
  obtain ⟨h1, h⟩ := cond_some_eq_none h
  obtain ⟨h2, h⟩ := cond_some_eq_none h
  obtain ⟨h3, h⟩ := cond_some_eq_none h
  obtain ⟨h4, h⟩ := cond_some_eq_none h
  obtain ⟨h5, h⟩ := cond_some_eq_none h
  obtain ⟨h6, _⟩ := cond_some_eq_none h
  obtain ⟨h1, hd⟩ := bool_or_eq_false h1
  obtain ⟨h1, hc⟩ := bool_or_eq_false h1
  obtain ⟨ha, hb⟩ := bool_or_eq_false h1
  refine ⟨⟨bool_not_eq_false ha, bool_not_eq_false hb, of_decide_eq_false hc,
    bool_not_eq_false hd⟩, fun x hx => ?_, fun x hx => ?_, memB_iff.mp (bool_not_eq_false h4), ?_,
    Refinement.inSort_eq_true (bool_not_eq_false h6)⟩
  · exact memB_iff.mp (List.all_eq_true.mp (bool_not_eq_false h2) x hx)
  · exact memB_iff.mp (List.all_eq_true.mp (bool_not_eq_false h3) x hx)
  · obtain ⟨x, hx, hn⟩ := exists_of_all_false h5
    exact ⟨x, hx, memB_false.mp hn⟩

theorem linkEdge_mem {σ : State N} {src : N} {P : Program (PiAtom N)} {l l' : Lit N}
    (h : LinkEdge σ src (wfsInterp P) l l') : (l, l') ∈ linkEdges σ src (wfs P) := by
  unfold linkEdges
  dsimp only
  rcases h with ⟨c, hc, hr, (⟨hl, m, hm, rfl⟩ | ⟨hl, m, hm, rfl⟩)⟩ |
      ⟨x, c, hU, ⟨b, hb, hrb, hlive⟩, hl, hl'⟩
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, hr⟩, ?_⟩)
    exact List.mem_append_left _ (mem_pairsOf hl (List.mem_map.mpr ⟨m, hm, rfl⟩))
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, hr⟩, ?_⟩)
    exact List.mem_append_right _ (mem_pairsOf hl (List.mem_map.mpr ⟨m, hm, rfl⟩))
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x, c),
      List.mem_filterMap.mpr ⟨.imp x c, hU, ?_⟩, mem_pairsOf hl hl'⟩)
    have hany : (σ.alg.bounds.filter fun b => σ.alg.refines src b).any
        (fun b => liveIn (wfs P) b .pos (.imp x c)) = true :=
      any_of_mem (List.mem_filter.mpr ⟨hb, hrb⟩) (memB_iff.mpr hlive)
    show (bif _ then some (x, c) else none) = some (x, c)
    rw [hany]
    rfl

omit [Ord N] in
theorem linkStep_sub (E : List (Lit N × Lit N)) (S : List (Lit N)) : S ⊆ linkStep E S :=
  fun _ h => mem_addNew_left h

omit [Ord N] in
/-- **The closure of M1(i) is sound**: a set that holds `S` and is closed under one more round of
`linkStep` holds every literal reachable from `S` along an edge relation that `E` lists. -/
theorem linkReach_mem {Rel : Lit N → Lit N → Prop} {E : List (Lit N × Lit N)}
    {S R : List (Lit N)} (hE : ∀ l l', Rel l l' → (l, l') ∈ E) (hS : S ⊆ R)
    (hR : linkStep E R ⊆ R) {l : Lit N} (h : LinkReach Rel S l) : l ∈ R := by
  induction h with
  | base h => exact hS h
  | step _ he ih =>
    apply hR
    apply mem_addNew_right
    refine List.mem_filterMap.mpr ⟨(_, _), hE _ _ he, ?_⟩
    show (bif memB _ R then some _ else none) = some _
    rw [memB_iff.mpr ih]
    rfl

theorem m1iRefusal_none {σ : State N} {r : Refinement N}
    (h : m1iRefusal σ r (wfs (pi σ [r.universal])) = none) :
    r.target ∉ r.criterion.relations ∧ ∀ M, IsWFM (pi σ [r.universal]) M →
      ¬ LinkReach (LinkEdge σ r.src M) (r.criterion.lits .pos) (.pos, .rel r.target) := by
  unfold m1iRefusal at h
  obtain ⟨h1, h⟩ := cond_some_eq_none h
  dsimp only at h
  obtain ⟨h2, h⟩ := cond_some_eq_none h
  obtain ⟨h3, _⟩ := cond_some_eq_none h
  refine ⟨memB_false.mp h1, fun M hM hreach => ?_⟩
  obtain rfl := hM.eq_wfsInterp
  have hmem := linkReach_mem (fun _ _ he => linkEdge_mem he)
    (sub_loop (fun x => linkStep_sub _ x) _ _) (subB_iff.mp (bool_not_eq_false h2)) hreach
  exact absurd hmem (memB_false.mp h3)

omit [Ord N] in
theorem m1iiRefusal_none {A : BoundaryAlgebra N} {r : Refinement N} (h : m1iiRefusal A r = none) :
    ∀ x ∈ r.criterion.handles, x ∈ A.handles r.src ∧ A.contingent r.src x = false := by
  unfold m1iiRefusal at h
  dsimp only at h
  obtain ⟨hfc, _⟩ := cond_some_eq_none h
  obtain ⟨hf, hc⟩ := bool_or_eq_false hfc
  intro x hx
  have hin := bool_not_eq_false (forall_of_any_false hf x hx)
  have hc' := forall_of_any_false hc x hx
  rw [hin, Bool.true_and] at hc'
  exact ⟨memB_iff.mp hin, hc'⟩

theorem m1iiiRefusal_none {σ : State N} {r : Refinement N} (h : m1iiiRefusal σ r = none) :
    (∃ x ∈ σ.alg.handles r.src, σ.alg.contingent r.src x = true ∧ x ∉ σ.alg.handles r.dst) →
      σ.alg.handles r.dst ≠ [] ∧ ∀ M, IsWFM (pi σ (r.probes σ.alg)) M →
        (∀ s ∈ σ.alg.handles r.src, s ∈ σ.alg.handles r.dst →
          ¬ M.tru (.live r.src .neg (r.inst s))) ∧
        ∃ s ∈ σ.alg.handles r.src, s ∈ σ.alg.handles r.dst ∧
          (∀ a ∈ r.targetInst s, ¬ Refuted M r.src a) ∧ M.tru (.live r.src .pos (r.inst s)) := by
  rintro ⟨x, hx, hcx, hnx⟩
  unfold m1iiiRefusal at h
  dsimp only at h
  have hany : (σ.alg.handles r.src).any
      (fun h => σ.alg.contingent r.src h && !memB h (σ.alg.handles r.dst)) = true :=
    any_of_mem hx (by rw [hcx, memB_false.mpr hnx]; rfl)
  rcases cond_none_eq_none h with h1 | h
  · rw [hany] at h1
    exact nomatch h1
  obtain ⟨hne, h⟩ := cond_some_eq_none h
  obtain ⟨P, hP, h⟩ := withValues_eq_none h
  obtain rfl := evalPi_ok hP
  obtain ⟨hsurv, h⟩ := cond_some_eq_none h
  have hwit := cond_none_some_eq_none h
  refine ⟨(fun he => by rw [he] at hne; exact (nomatch hne)), fun M hM => ?_⟩
  have hiff := fun (a : Item N) => pi_refuted_iff (b := r.src) (a := a) hM
  obtain rfl := hM.eq_wfsInterp
  refine ⟨fun s hs hsd hl => ?_, ?_⟩
  · have := forall_of_any_false hsurv s (List.mem_filter.mpr ⟨hs, memB_iff.mpr hsd⟩)
    have h2 : memB (PiAtom.live r.src .neg (r.inst s)) (wfs (pi σ (r.probes σ.alg))).1 = false := this
    exact absurd (memB_iff.mpr hl) (by rw [h2]; exact Bool.false_ne_true)
  · obtain ⟨s, hs, hsw⟩ := exists_of_any_true hwit
    obtain ⟨hs, hsd⟩ := List.mem_filter.mp hs
    obtain ⟨hall, hlive⟩ := bool_and_eq_true hsw
    refine ⟨s, hs, memB_iff.mp hsd, fun a ha hra => ?_, memB_iff.mp hlive⟩
    have hf := bool_not_eq_true (List.all_eq_true.mp hall a ha)
    rw [(hiff a).mpr hra] at hf
    exact nomatch hf

theorem m1ivRefusal_none {σ : State N} {r : Refinement N} (h : m1ivRefusal σ r = none) :
    ∀ M, IsWFM (pi σ (r.bindQuery σ.alg)) M → ∀ x ∈ σ.alg.handles r.src,
      (x ∈ σ.alg.handles r.dst ↔ ¬ M.tru (.live r.src .neg (r.inst x))) := by
  unfold m1ivRefusal at h
  obtain ⟨P, hP, h⟩ := withValues_eq_none h
  obtain rfl := evalPi_ok hP
  intro M hM x hx
  obtain rfl := hM.eq_wfsInterp
  have hne := cond_none_some_eq_none (forall_of_findSome?_none h x hx)
  show x ∈ _ ↔ ¬ (_ ∈ (wfs _).1)
  unfold liveIn at hne
  cases hd : memB x (σ.alg.handles r.dst) <;>
    cases hl : memB (PiAtom.live r.src .neg (r.inst x)) (wfs (pi σ (r.bindQuery σ.alg))).1 <;>
    rw [hd, hl] at hne
  · exact nomatch hne
  · exact ⟨fun h => absurd h (memB_false.mp hd), fun h => absurd (memB_iff.mp hl) h⟩
  · exact ⟨fun _ h => absurd (memB_iff.mpr h) (by rw [hl]; exact Bool.false_ne_true),
      fun _ => memB_iff.mp hd⟩
  · exact nomatch hne

/-- **MT-7 (2)–(5), by construction.** When the check admits `r` in `σ`, every condition of
`M1M2Conditions` holds: the Bool reads of `m1m2` are those conditions over the well-founded models
of `Π(Σ)`, with `Live` the truth of a `live` atom, a closed reachable set (so no fuel cuts a path
short), the free handles of `δ`, and the algebra's judgment of contingent handles. -/
theorem m1m2_sound {σ : State N} {r : Refinement N} (h : m1m2 σ r = true) : M1M2Conditions σ r := by
  have h0 : m1m2Refusal σ r = none := by
    unfold m1m2 at h
    cases he : m1m2Refusal σ r with
    | none => rfl
    | some e => rw [he] at h; exact nomatch h
  unfold m1m2Refusal at h0
  obtain ⟨hpre, h0⟩ := orElse_eq_none h0
  obtain ⟨hsub, hdom, hbd, htgt, hexc, hsort⟩ := preRefusal_none hpre
  obtain ⟨P, hP, h0⟩ := withValues_eq_none h0
  obtain rfl := evalPi_ok hP
  obtain ⟨hm2, h0⟩ := orElse_eq_none h0
  obtain ⟨hm1i, h0⟩ := orElse_eq_none h0
  obtain ⟨hm1ii, h0⟩ := orElse_eq_none h0
  obtain ⟨hm1iii, hm1iv⟩ := orElse_eq_none h0
  exact {
    subBoundary := hsub
    inDomains := hdom
    inBounds := hbd
    targetOccurs := htgt
    excises := hexc
    inSort := hsort
    refuted := fun M hM => (pi_refuted_iff hM).mp (cond_none_some_eq_none hm2)
    nonCircular := m1iRefusal_none hm1i
    namesOnly := m1iiRefusal_none hm1ii
    excessWitness := m1iiiRefusal_none hm1iii
    domainBinding := m1ivRefusal_none hm1iv }

end Conditions

/-! ## Verdicts -/

section Verdicts

variable [DecidableEq N] [Ord N]

omit [DecidableEq N] [Ord N] in
/-- No refusal reads `admitted`. -/
theorem Refusal.verdict_ne_admitted (e : Refusal N) : e.verdict ≠ .admitted := by
  cases e with
  | namesHandle f c => cases f <;> intro h <;> cases h
  | _ => intro h; cases h

/-- The verdict is `admitted` exactly when the check admits. -/
theorem m1m2_of_verdict {σ : State N} {r : Refinement N} (h : m1m2Verdict σ r = .admitted) :
    m1m2 σ r = true := by
  unfold m1m2Verdict at h
  unfold m1m2
  cases he : m1m2Refusal σ r with
  | none => rfl
  | some e => rw [he] at h; exact absurd h e.verdict_ne_admitted

end Verdicts

end ULFormal.Pi
