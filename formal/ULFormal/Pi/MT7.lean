import ULFormal.Pi.Refine
import ULFormal.Pi.MT5

/-!
# MT-7: the `M1 + M2` guarantees of `RefineBoundary`

`spec/metatheory.md` MT-7, for the transitions model of `ULFormal.Pi.Refine`.

* **(1) The transition** (`pi_refine`). An admitted `RefineBoundary` tracks nothing, so `Π(Σ)` is the
  same program after it, for every query: it changes no status and erases no refutation.
* **(1) Non-Erasure** (`pi_mt7_non_erasure`). A base counterexample observation `Observe⁻(B₀, A(w))`
  on `B` or a boundary `B₀` above it, with `w ∈ Dom(D)`, refutes `(B, ∀(x : D) A(x))` once the
  universal is tracked or queried: the Base record, downward heredity and the `∀` counterexample
  rule give `rec(B, -, ∀(x : D) A(x))` by rules with no negative premise, so the atom is true in
  the well-founded model of `Π(Σ)` for every such query, and the slot is `Excluded` or in
  `Collision` (`pi_refuted_iff`). Every transition keeps what `σ` tracks, `B` and `B₀` in `𝔅(Σ)`,
  `B ⊑ B₀` and `w ∈ Dom(D)` (`Reach.tracked_sub`, `Reach.grows`); so the slot stays refuted in every
  downstream state in which the observation is still in force, for every query that holds the universal, and
  for every query at all when the state tracks it; only a `Retract` of the observation's position
  takes it out (`Step.keeps_observation`).
  The proof does not use the admission check: non-erasure is a property of the transitions and of
  the counterexample rule.
* **(2)–(5) by construction** (`m1m2_sound`). Every condition that `m1m2` checks holds, as a
  condition on the well-founded models of `Π(Σ)` with the check's query sets
  (`M1M2Conditions`): the M2 premise, M1(i) as unreachability of the universal on `B'` along the
  moves and links of CORE-22 (`LinkReach`, `LinkEdge`, `Touches`), M1(ii), M1(iii) and M1(iv). That `m1m2` decides as the kernel's `refineBoundary` does is tested by
  `test/formal/lean-pi.ts`, not proved.
* **Obligations** (`refinementObligations_iff`, `Reach.refinements_sub`). An admitted refinement
  stays in every downstream state, and `(r, v)` is an obligation there exactly when `v ∈ Dom(B')`
  carries `Live -δ(v)` on `B`, with the universal and every `δ(h)` queried.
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

/-- A state whose observations, constraints, past items and recorded theorems include those of `σ`
tracks every item `σ` tracks. -/
theorem State.tracked_sub {σ σ' : State N}
    (ho : ∀ o ∈ σ.observations, o ∈ σ'.observations)
    (hi : ∀ c ∈ σ.incompatibilities, c ∈ σ'.incompatibilities)
    (hc : ∀ c ∈ σ.collapses, c ∈ σ'.collapses) (hh : ∀ x ∈ σ.history, x ∈ σ'.history)
    (ht : ∀ t ∈ σ.theorems, t ∈ σ'.theorems) : ∀ x ∈ σ.tracked, x ∈ σ'.tracked := by
  intro x hx
  rw [State.mem_tracked] at hx ⊢
  rcases hx with h | h | h | h | h | h
  · obtain ⟨o, ho', rfl⟩ := List.mem_map.mp h
    exact Or.inl (List.mem_map.mpr ⟨o, ho o ho', rfl⟩)
  · obtain ⟨c, hc', hx⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨c, hi c hc', hx⟩))
  · obtain ⟨c, hc', hx⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨c, hc c hc', hx⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hh x h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · obtain ⟨t, ht', hx⟩ := List.mem_flatMap.mp h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨t, ht t ht', hx⟩)))))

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
      (fun _ h => h) (fun _ h => h)
  | retract i => exact fun x hx => ((retract_shrinks _ i).tracked x).mpr hx
  | withdraw c => exact fun x hx => ((withdraw_shrinks _ c).tracked x).mpr hx
  | constrain c =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => List.mem_append_left _ h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h)
  | collapse c =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => h) (fun _ h => List.mem_append_left _ h)
      (fun _ h => h) (fun _ h => h)
  | recordTheorem t =>
    exact State.tracked_sub (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => List.mem_append_left _ h)
  | _ => exact fun _ h => h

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

/-- **MT-7 (1), the transition leaves `Π(Σ)` as it was.** `RefineBoundary` tracks nothing, so the
program after it is the program before it, for every query: no status and no authority changes. -/
theorem pi_refine (σ : State N) (r : Refinement N) (Q : List (Item N)) :
    pi (σ.refine r) Q = pi σ Q := rfl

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

/-- **A base counterexample refutes a universal queried or tracked** (the state-local part of (1)).
If `Observe⁻(B₀, A')` is in force, `B ⊑ B₀`, the query `Q` holds the universal `∀(x : D) A(x)` or `σ`
tracks it, and `A'` is the instance `A(w)` of some `w ∈ Dom(D)`, then `rec(B, -, ∀(x : D) A(x))` is
true in the well-founded model of `Π(Σ)` for `Q`: the Base record, downward heredity and the `∀`
counterexample rule derive it with no negative premise. -/
theorem pi_counterexample_refutes {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {o : Observation N} {B d w : N} {body : Item N}
    (hu : Item.quant .all d body ∈ Q ++ σ.tracked) (ho : o ∈ σ.observations) (hop : o.p = .neg)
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
  have ha : (Item.quant .all d body).canon ∈ univ σ Q :=
    roots_sub_univ σ Q (mem_roots.mpr ⟨_, List.mem_append.mpr (List.mem_append.mp hu).symm, rfl⟩)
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
`(B, ∀(x : D) A(x))` keeps its `−` record and so is `Excluded` or in `Collision`, for every query
that holds the universal, and for every query at all when `σ'` tracks it.
The admission check plays no part; it is not assumed. -/
theorem pi_mt7_non_erasure {σ σ' : State N} {r : Refinement N} {o : Observation N} {B d w : N}
    {body : Item N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hu : r.universal = .quant .all d body) (hop : o.p = .neg)
    (hB : B ∈ σ.alg.bounds) (hob : o.b ∈ σ.alg.bounds) (href : σ.alg.refines B o.b = true)
    (hw : w ∈ σ.alg.handles d) (hinst : (body.canon.open w).canon = o.item.canon)
    (hreach : Reach (σ.refine r) σ') (hkeep : o ∈ σ'.observations)
    (hq : r.universal ∈ Q ++ σ'.tracked) (hM : IsWFM (pi σ' Q) M) :
    M.tru (.record B .neg r.universal.canon) ∧
      (statusOf (wfs (pi σ' Q)) B r.universal.canon).refuted = true := by
  have hg : σ.alg.Grows σ'.alg := hreach.grows
  rw [hu] at hq ⊢
  have h := pi_counterexample_refutes hM hq hkeep hop (hg.bounds _ hB) (hg.bounds _ hob)
    (hg.refines _ _ href) (hg.handles _ _ hw) hinst
  exact ⟨h, (pi_refuted_iff hM).mpr (Or.inr h)⟩

end NonErasure

/-! ## Obligations -/

section Obligations

variable [DecidableEq N] [Ord N]

/-- **The revision obligations** (item 7, M1(iv)): `(r, v)` is an obligation exactly when `r` is
an admitted refinement, `v ∈ Dom(B')` and `δ(v)` is `Live -` on `B` in the well-founded model of
`Π(Σ)` for the query set of M1(iv) (`Refinement.bindQuery`). With `Reach.refinements_sub`, an
admitted refinement is checked in every downstream state. -/
theorem refinementObligations_iff {σ : State N} {r : Refinement N} {P : Program (PiAtom N)}
    (hP : evalPi σ (r.bindQuery σ.alg) = .ok P) {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ (r.bindQuery σ.alg)) M) {v : N} :
    (r, v) ∈ refinementObligations σ ↔
      r ∈ σ.refinements ∧ v ∈ σ.alg.handles r.dst ∧ M.tru (.live r.src .neg (r.inst v)) := by
  obtain rfl := evalPi_ok hP
  obtain rfl := hM.eq_wfsInterp
  unfold refinementObligations
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r', hr', hm⟩
    cases hP' : evalPi σ (r'.bindQuery σ.alg) with
    | error _ => rw [hP'] at hm; exact nomatch hm
    | ok P' =>
      rw [hP'] at hm
      dsimp only at hm
      obtain ⟨v', hv', he⟩ := List.mem_map.mp hm
      cases he
      rw [hP] at hP'
      cases hP'
      obtain ⟨hv, hl⟩ := List.mem_filter.mp hv'
      exact ⟨hr', hv, memB_iff.mp hl⟩
  · rintro ⟨hr, hv, hl⟩
    refine ⟨r, hr, ?_⟩
    rw [hP]
    dsimp only
    exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, memB_iff.mpr hl⟩, rfl⟩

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

end Reading

/-! ## (2)–(5): the conditions the check admits on -/

section Conditions

variable [DecidableEq N] [Ord N]

/-- A step of a path of M1(i) in the model `M` of `Π(Σ)` for the query `Q` (CORE-22): one constructor
for each move and for each link that does not start from `δ` itself, between nodes `(D, l)` of a
boundary and a signed literal. -/
inductive LinkEdge (σ : State N) (Q : List (Item N)) (M : Interp (PiAtom N)) :
    LinkNode N → LinkNode N → Prop where
  /-- Move, downward heredity: from `(D, l)` to `(D', l)` when `D' ⊑ D`. -/
  | down {d d' : N} {l : Lit N} : d' ∈ σ.alg.bounds → σ.alg.refines d' d = true →
      LinkEdge σ Q M (d, l) (d', l)
  /-- Move, Cover-Gluing and `∨` by cover: from `(D, l)` to `(D', l)` when `D` is a cell of a witnessed
  cover of `D'`. -/
  | cell {d d' : N} {l : Lit N} {cells : List N} : d' ∈ σ.alg.bounds → cells ∈ σ.alg.covers d' →
      d ∈ cells → LinkEdge σ Q M (d, l) (d', l)
  /-- Link on `D`: from `+A` to `+C` for a conditional `A → C` that is `Live +` on `D`. -/
  | conditional {d : N} {x c : Item N} {l l' : Lit N} : d ∈ σ.alg.bounds →
      Item.imp x c ∈ univ σ Q → M.tru (.live d .pos (.imp x c)) → l ∈ x.lits .pos →
      l' ∈ c.lits .pos → LinkEdge σ Q M (d, l) (d, l')
  /-- Link on `D`: from `+S` to `+A` for a universal with the domain constraint `S` and the body `A`
  that is `Live +` on `D`. -/
  | constrained {d e : N} {body δ : Item N} {l l' : Lit N} : d ∈ σ.alg.bounds →
      Item.quantC .all e body δ ∈ univ σ Q → M.tru (.live d .pos (.quantC .all e body δ)) →
      l ∈ δ.lits .pos → l' ∈ body.lits .pos → LinkEdge σ Q M (d, l) (d, l')
  /-- Link on `D`: from `+A` to `-C` for an incompatibility `A ⊥ C` registered on `D` or above. -/
  | incompatible {d : N} {c : Incompatibility N} {l l' : Lit N} : d ∈ σ.alg.bounds →
      c ∈ σ.incompatibilities → σ.alg.refines d c.b = true → l ∈ c.left.lits .pos →
      l' ∈ c.right.lits .neg → LinkEdge σ Q M (d, l) (d, l')
  /-- Link on `D`: from `+C` to `-A` for an incompatibility `A ⊥ C` registered on `D` or above. -/
  | incompatible' {d : N} {c : Incompatibility N} {l l' : Lit N} : d ∈ σ.alg.bounds →
      c ∈ σ.incompatibilities → σ.alg.refines d c.b = true → l ∈ c.right.lits .pos →
      l' ∈ c.left.lits .neg → LinkEdge σ Q M (d, l) (d, l')
  /-- Link on `D`: from `+≈_E`, with `D ⊑ E`, to the literal of a relational atom native to `E` that is
  `Live` on `D`, with the sign it is `Live` with. -/
  | congruence {d e rel : N} {roles : List (N × Term N)} {p : Pol} : d ∈ σ.alg.bounds →
      e ∈ σ.alg.bounds → σ.alg.refines d e = true → Item.atom rel roles ∈ univ σ Q →
      σ.alg.native e rel = true → M.tru (.live d p (.atom rel roles)) →
      LinkEdge σ Q M (d, (.pos, .eqv e)) (d, (p, .rel rel))
  /-- Link of a recorded theorem in force: from a literal of a base observation it names, on the
  boundary of the observation, to a literal of its item on its own boundary. -/
  | theoremBase {t : RecordedTheorem N} {o : Observation N} {l l' : Lit N} : t ∈ σ.theorems →
      t.b ∈ σ.alg.bounds → t.inForce σ = true → o ∈ t.bases → l ∈ o.item.lits o.p →
      l' ∈ t.item.lits t.p → LinkEdge σ Q M (o.b, l) (t.b, l')
  /-- Link of a recorded theorem in force: from a literal of a ground it requires, on the boundary of
  the ground, to a literal of its item on its own boundary. -/
  | theoremGround {t : RecordedTheorem N} {g : Ground N} {l l' : Lit N} : t ∈ σ.theorems →
      t.b ∈ σ.alg.bounds → t.inForce σ = true → g ∈ t.grounds → l ∈ g.item.lits g.p →
      l' ∈ t.item.lits t.p → LinkEdge σ Q M (g.b, l) (t.b, l')

/-- What `δ` *touches* (CORE-22, item 3), which the link to a reflection of a stage that lies ahead
reads: a set of literals without signs and without boundaries. -/
inductive Touches (σ : State N) (Q : List (Item N)) (M : Interp (PiAtom N)) (δ : Item N) :
    LitAtom N → Prop where
  /-- The literals of `δ`. -/
  | start {a : LitAtom N} : a ∈ δ.litAtoms → Touches σ Q M δ a
  /-- The literals that a link leads to from there, sign and boundary dropped. -/
  | link {d d' : N} {l l' : Lit N} : Touches σ Q M δ l.2 → LinkEdge σ Q M (d, l) (d', l') →
      Touches σ Q M δ l'.2
  /-- The literals of a reflection item of a stage that has closed, which `δ` has a link to. -/
  | closedReflection {x : Item N} {a : LitAtom N} : x ∈ univ σ Q → σ.closedLink δ x = true →
      a ∈ x.litAtoms → Touches σ Q M δ a
  /-- The other literals of every tracked or queried item that carries it. -/
  | item {x : Item N} {a a' : LitAtom N} : Touches σ Q M δ a → x ∈ σ.tracked ++ Q →
      a ∈ x.litAtoms → a' ∈ x.litAtoms → Touches σ Q M δ a'
  /-- The literals of every reflection item that judges an item that carries it. -/
  | judged {x t : Item N} {a a' : LitAtom N} : Touches σ Q M δ a → x ∈ univ σ Q → t ∈ x.judged →
      a ∈ t.litAtoms → a' ∈ x.litAtoms → Touches σ Q M δ a'

/-- The nodes that a path of M1(i) reaches from `δ`: each literal of `+δ` on every boundary, what a
move or a link of `LinkEdge` leads to, and the link from `δ` to a reflection item with a stage. -/
inductive LinkReach (σ : State N) (Q : List (Item N)) (M : Interp (PiAtom N)) (δ : Item N) :
    LinkNode N → Prop where
  /-- Each literal of `+δ` on every boundary of `𝔅(Σ)`. -/
  | start {d : N} {l : Lit N} : d ∈ σ.alg.bounds → l ∈ δ.lits .pos → LinkReach σ Q M δ (d, l)
  /-- A move or a link from a node that is reached. -/
  | step {n n' : LinkNode N} : LinkReach σ Q M δ n → LinkEdge σ Q M n n' → LinkReach σ Q M δ n'
  /-- Link from `δ` to a literal of either sign of a reflection item whose stage has closed, on every
  boundary, when a literal of `δ` touched, at that stage, a literal of the item it judges: which ones
  did is data of `Σ` (`State.reflectionLinks`). -/
  | closedReflection {d : N} {x : Item N} {p : Pol} {l : Lit N} : d ∈ σ.alg.bounds → x ∈ univ σ Q →
      σ.closedLink δ x = true → l ∈ x.lits p → LinkReach σ Q M δ (d, l)
  /-- Link from `δ` to a literal of either sign of a reflection item whose stage lies ahead, on every
  boundary, when `δ` touches a literal of the item it judges. -/
  | reflectionAhead {d : N} {x t : Item N} {a : LitAtom N} {p : Pol} {l : Lit N} :
      d ∈ σ.alg.bounds → x ∈ univ σ Q → σ.liesAhead x = true → t ∈ x.judged → a ∈ t.litAtoms →
      Touches σ Q M δ a → l ∈ x.lits p → LinkReach σ Q M δ (d, l)

/-- **The conditions of MT-7 (2)–(5) and the M2 premise**, as `RefineBoundary(B → B')` for the
request `r` meets them in `σ`, read over the well-founded models of `Π(Σ)` with the query sets of
the check: `[u]` for M2, `u` with `δ(h)` of every `h ∈ Dom(B)` for M1(i) and M1(iv)
(`Refinement.bindQuery`), and `u` with `δ(s)` and `A(s)` of every surviving `s` for M1(iii)
(`Refinement.probes`). `B` is `r.src`, `B'` is `r.dst`, `u` is `r.universal`, and `δ(h)` is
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
  /-- **(2), M1(i)**: `δ` does not name the target relation, and from no signed literal of `δ`, on any
  boundary of `𝔅(Σ)`, do the links of `Σ` (CORE-22) reach a signed literal of the universal on
  `B'`. -/
  nonCircular : r.target ∉ r.criterion.relations ∧
    ∀ M, IsWFM (pi σ (r.bindQuery σ.alg)) M → ∀ l ∈ r.universal.lits .pos,
      ¬ LinkReach σ (r.bindQuery σ.alg) M r.criterion (r.dst, l)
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

omit [DecidableEq N] [Ord N] in
/-- The polarity an item is read with changes the signs of its literals alone. -/
theorem Item.lits_atoms {a : LitAtom N} : ∀ (x : Item N) (p q : Pol),
    a ∈ (x.lits p).map (·.2) → a ∈ (x.lits q).map (·.2)
  | .atom _ _, _, _, h => h
  | .bot, _, _, h => h
  | .equiv _ _ _, _, _, h => h
  | .ref _, _, _, h => h
  | .flip x, p, q, h => Item.lits_atoms x p.opp q.opp h
  | .quant _ _ x, p, q, h => Item.lits_atoms x p q h
  | .and x y, p, q, h => by
    unfold Item.lits at h ⊢
    rw [List.map_append, List.mem_append] at h ⊢
    exact h.imp (Item.lits_atoms x p q) (Item.lits_atoms y p q)
  | .or x y, p, q, h => by
    unfold Item.lits at h ⊢
    rw [List.map_append, List.mem_append] at h ⊢
    exact h.imp (Item.lits_atoms x p q) (Item.lits_atoms y p q)
  | .imp x y, p, q, h => by
    unfold Item.lits at h ⊢
    rw [List.map_append, List.mem_append] at h ⊢
    exact h.imp (Item.lits_atoms x p.opp q.opp) (Item.lits_atoms y p q)
  | .quantC .ex _ x y, p, q, h => by
    unfold Item.lits at h ⊢
    rw [List.map_append, List.mem_append] at h ⊢
    exact h.imp (Item.lits_atoms y p q) (Item.lits_atoms x p q)
  | .quantC .all _ x y, p, q, h => by
    unfold Item.lits at h ⊢
    rw [List.map_append, List.map_append, List.mem_append, List.mem_append] at h ⊢
    exact h.imp (Or.imp (Item.lits_atoms y p q) (Item.lits_atoms y p.opp q.opp))
      (Item.lits_atoms x p q)
  | .refl _ _ _ _ t, _, _, h => by
    unfold Item.lits at h ⊢
    cases hr : t.relations with
    | nil => rw [hr] at h; exact h
    | cons r rs =>
      rw [hr] at h
      dsimp only at h ⊢
      rw [List.map_map] at h ⊢
      exact h

omit [DecidableEq N] [Ord N] in
/-- A literal of an item, of either sign, is one of its literals without signs. -/
theorem mem_litAtoms {x : Item N} {p : Pol} {l : Lit N} (h : l ∈ x.lits p) : l.2 ∈ x.litAtoms :=
  Item.lits_atoms x p .pos (List.mem_map.mpr ⟨l, h, rfl⟩)

omit [Ord N] in
theorem linkMoves_mem {A : BoundaryAlgebra N} {d d' : N} {l : Lit N} (hd : d' ∈ A.bounds)
    (h : A.refines d' d = true ∨ ∃ cells ∈ A.covers d', d ∈ cells) :
    (d', l) ∈ linkMoves A (d, l) := by
  refine List.mem_map.mpr ⟨d', List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩
  dsimp only
  rcases h with h | ⟨cells, hc, hdc⟩
  · rw [h, Bool.true_or]
  · rw [any_of_mem hc (memB_iff.mpr hdc), Bool.or_true]

/-- **Every link is listed**: what `LinkEdge` leads to is a move, or a block of `linkEdges` holds it. -/
theorem linkEdge_mem {σ : State N} {Q : List (Item N)} {P : Program (PiAtom N)} {n n' : LinkNode N}
    (h : LinkEdge σ Q (wfsInterp P) n n') : n' ∈ linkMoves σ.alg n ∨
      ∃ e ∈ linkEdges σ Q (wfs P), e.src = n.1 ∧ n.2 ∈ e.prem ∧ e.dst = n'.1 ∧ n'.2 ∈ e.concl := by
  have on : ∀ {d : N} {e : LinkBlock N}, d ∈ σ.alg.bounds → e ∈ linksOn σ (univ σ Q) (wfs P) d →
      e ∈ linkEdges σ Q (wfs P) := fun hd he =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hd, he⟩)
  have thm : ∀ {t : RecordedTheorem N} {e : LinkBlock N}, t ∈ σ.theorems → t.b ∈ σ.alg.bounds →
      t.inForce σ = true →
      e ∈ t.bases.map (fun o => (⟨o.b, o.item.lits o.p, t.b, t.item.lits t.p⟩ : LinkBlock N)) ++
        t.grounds.map (fun g => ⟨g.b, g.item.lits g.p, t.b, t.item.lits t.p⟩) →
      e ∈ linkEdges σ Q (wfs P) := fun ht hb hf he => by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ht, ?_⟩)
    unfold theoremLinks
    rw [memB_iff.mpr hb, hf]
    exact he
  cases h with
  | down hd hr => exact Or.inl (linkMoves_mem hd (Or.inl hr))
  | cell hd hc hdc => exact Or.inl (linkMoves_mem hd (Or.inr ⟨_, hc, hdc⟩))
  | @conditional d x c l l' hd hU hlive hl hl' =>
    refine Or.inr ⟨⟨d, x.lits .pos, d, c.lits .pos⟩, on hd (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, hU, ?_⟩))), rfl, hl, rfl, hl'⟩
    dsimp only [liveIn]
    rw [memB_iff.mpr hlive]
    exact List.mem_singleton_self _
  | @constrained d e body δ l l' hd hU hlive hl hl' =>
    refine Or.inr ⟨⟨d, δ.lits .pos, d, body.lits .pos⟩, on hd (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, hU, ?_⟩))), rfl, hl, rfl, hl'⟩
    dsimp only [liveIn]
    rw [memB_iff.mpr hlive]
    exact List.mem_singleton_self _
  | incompatible hd hc hr hl hl' =>
    exact Or.inr ⟨_, on hd (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hc, hr⟩, List.mem_cons_self ..⟩))),
      rfl, hl, rfl, hl'⟩
  | incompatible' hd hc hr hl hl' =>
    exact Or.inr ⟨_, on hd (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hc, hr⟩,
        List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))), rfl, hl, rfl, hl'⟩
  | @congruence d e rel roles p hd he hr hU hn hlive =>
    refine Or.inr ⟨_, on hd (List.mem_append_right _
      (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hr⟩, rfl⟩)), rfl, List.mem_singleton_self _,
      rfl, List.mem_flatMap.mpr ⟨_, hU, ?_⟩⟩
    dsimp only
    rw [hn]
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr
      ⟨by cases p <;> simp [pols], memB_iff.mpr hlive⟩, rfl⟩
  | theoremBase ht hb hf ho hl hl' =>
    exact Or.inr ⟨_, thm ht hb hf (List.mem_append_left _ (List.mem_map.mpr ⟨_, ho, rfl⟩)),
      rfl, hl, rfl, hl'⟩
  | theoremGround ht hb hf hg hl hl' =>
    exact Or.inr ⟨_, thm ht hb hf (List.mem_append_right _ (List.mem_map.mpr ⟨_, hg, rfl⟩)),
      rfl, hl, rfl, hl'⟩

omit [Ord N] in
theorem linkStep_sub (A : BoundaryAlgebra N) (E : List (LinkBlock N)) (S : List (LinkNode N)) :
    S ⊆ linkStep A E S :=
  fun _ h => mem_addNew_left h

theorem touchStep_sub (σ : State N) (Q : List (Item N)) (E : List (LinkBlock N))
    (T : List (LitAtom N)) : T ⊆ touchStep σ Q E T :=
  fun _ h => mem_addNew_left h

/-- **The set of what `δ` touches is sound**: a set that holds what `δ` touches at the start and is
closed under one more round of `touchStep` holds every literal that `δ` touches. -/
theorem touches_mem {σ : State N} {Q : List (Item N)} {P : Program (PiAtom N)} {δ : Item N}
    {T : List (LitAtom N)} (hS : touchStart σ Q δ ⊆ T)
    (hT : touchStep σ Q (linkEdges σ Q (wfs P)) T ⊆ T) {a : LitAtom N}
    (h : Touches σ Q (wfsInterp P) δ a) : a ∈ T := by
  induction h with
  | start h => exact hS (List.mem_append_left _ h)
  | link _ he ih =>
    rcases linkEdge_mem he with hm | ⟨e, heE, _, hp, _, hc⟩
    · obtain ⟨_, _, hq⟩ := List.mem_map.mp hm
      cases hq
      exact ih
    · refine hT (mem_addNew_right (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨e, heE, ?_⟩))))
      rw [any_of_mem hp (memB_iff.mpr ih)]
      exact List.mem_map.mpr ⟨_, hc, rfl⟩
  | closedReflection hx hc ha =>
    exact hS (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hx, hc⟩, ha⟩))
  | item _ hx ha ha' ih =>
    refine hT (mem_addNew_right (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, hx, ?_⟩))))
    rw [any_of_mem ha (memB_iff.mpr ih)]
    exact ha'
  | judged _ hx ht ha ha' ih =>
    refine hT (mem_addNew_right (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hx, ?_⟩)))
    rw [any_of_mem ht (any_of_mem ha (memB_iff.mpr ih))]
    exact ha'

/-- **The closure of M1(i) is sound**: a set that holds the nodes a path starts from and is closed
under one more round of `linkStep` holds every node that a path reaches from `δ`. The set `T` that the
reflections ahead are read with needs to be closed only when there is one. -/
theorem linkReach_mem {σ : State N} {Q : List (Item N)} {P : Program (PiAtom N)} {δ : Item N}
    {T : List (LitAtom N)} {R : List (LinkNode N)}
    (hT : ∀ x ∈ univ σ Q, σ.liesAhead x = true → ∀ a, Touches σ Q (wfsInterp P) δ a → a ∈ T)
    (hS : linkStart σ δ (linkedReflections σ Q δ T) ⊆ R)
    (hR : linkStep σ.alg (linkEdges σ Q (wfs P)) R ⊆ R) {n : LinkNode N}
    (h : LinkReach σ Q (wfsInterp P) δ n) : n ∈ R := by
  have refl : ∀ {d : N} {x : Item N} {p : Pol} {l : Lit N}, d ∈ σ.alg.bounds →
      x ∈ linkedReflections σ Q δ T → l ∈ x.lits p → (d, l) ∈ R := fun {_ _ p _} hd hx hl => by
    refine hS (List.mem_flatMap.mpr ⟨_, hd, List.mem_map.mpr ⟨_, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, hx, ?_⟩), rfl⟩⟩)
    cases p with
    | pos => exact List.mem_append_left _ hl
    | neg => exact List.mem_append_right _ hl
  induction h with
  | start hd hl =>
    exact hS (List.mem_flatMap.mpr ⟨_, hd, List.mem_map.mpr ⟨_, List.mem_append_left _ hl, rfl⟩⟩)
  | step _ he ih =>
    refine hR (mem_addNew_right ?_)
    rcases linkEdge_mem he with hm | ⟨e, heE, hs, hp, hd, hc⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ih, hm⟩)
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, heE, ?_⟩)
      rw [any_of_mem hp (memB_iff.mpr (by rw [hs]; exact ih))]
      exact List.mem_map.mpr ⟨_, hc, by rw [hd]⟩
  | closedReflection hd hx hc hl =>
    exact refl hd (List.mem_filter.mpr ⟨hx, by rw [hc, Bool.true_or]⟩) hl
  | reflectionAhead hd hx ha ht hat htch hl =>
    exact refl hd (List.mem_filter.mpr ⟨hx, by
      rw [ha, any_of_mem ht (any_of_mem hat (memB_iff.mpr (hT _ hx ha _ htch))), Bool.true_and,
        Bool.or_true]⟩) hl

theorem m1iRefusal_none {σ : State N} {r : Refinement N} (h : m1iRefusal σ r = none) :
    r.target ∉ r.criterion.relations ∧
      ∀ M, IsWFM (pi σ (r.bindQuery σ.alg)) M → ∀ l ∈ r.universal.lits .pos,
        ¬ LinkReach σ (r.bindQuery σ.alg) M r.criterion (r.dst, l) := by
  unfold m1iRefusal at h
  obtain ⟨h1, h⟩ := cond_some_eq_none h
  dsimp only at h
  obtain ⟨P, hP, h⟩ := withValues_eq_none h
  obtain rfl := evalPi_ok hP
  obtain ⟨h2, h⟩ := cond_some_eq_none h
  obtain ⟨h3, h⟩ := cond_some_eq_none h
  obtain ⟨h4, _⟩ := cond_some_eq_none h
  refine ⟨memB_false.mp h1, fun M hM l hl hreach => ?_⟩
  obtain rfl := hM.eq_wfsInterp
  have hmem := linkReach_mem (fun x hx ha a hta => by
      rw [any_of_mem hx ha, Bool.true_and] at h2
      exact touches_mem (sub_loop (fun x => touchStep_sub _ _ _ x) _ _)
        (subB_iff.mp (bool_not_eq_false h2)) hta)
    (sub_loop (fun x => linkStep_sub _ _ x) _ _) (subB_iff.mp (bool_not_eq_false h3)) hreach
  exact absurd hmem (memB_false.mp (forall_of_any_false h4 l hl))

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
