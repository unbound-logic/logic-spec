import ULFormal.Pi.Cover

/-!
# MT-5 for `Π(Σ)`

`spec/metatheory.md` MT-5 read for the program `piOn σ U` of `spec/core.md` §5 item 14, for the
stratified program `piOn₂ σ U₀ U` (`piOn₂_mt5_*`), and for `pi σ Q`. The stratified readings take
`LowClosed σ U₀ U`: a sub-item in `U` of an item of `U₀` lies in `U₀`, which a closed `U(Σ, ∅)`
meets within every `U(Σ, Q)` (`lowClosed_univ`). A record `(B, +, A ∨ C)` is grounded by a witnessed cover `{Bᵢ} ▷ B` when every cell
carries a true `live(Bᵢ, +, A)` or `live(Bᵢ, +, C)`: the `Live` premises of the rule instance of
`∨` by cover over `{Bᵢ}` (`orCoverInst`). The theorems take the laws of items 4 and 5 that they use
as hypotheses (`ULFormal.Pi.MT4`, `ULFormal.Pi.Cover`).

* **Part 1** — `piOn_mt5_base_change`, and `pi_mt5_base_change` for `pi σ Q`: if `live(B, +, A ∨ C)`
  is true and the cells of a witnessed cover `{Bᵢ} ▷ B` carry `Live A` or `Live C`, then for every
  sub-boundary `B' ⊑ B` of `𝔅(Σ)` whose overlap with each cell is known, the base change
  `{Bᵢ ⊓ B' | Bᵢ known to overlap B'}` has a cell, each of its cells carries `Live A` or `Live C`
  (downward heredity from `Bᵢ`), it contains a ⊆-minimal witnessed cover of `B'` whose instance of
  `∨` by cover has a rule of `Π(Σ)` with a true body, and `live(B', +, A ∨ C)` is true.
* **Part 2** — `piOn_mt5_or_elim`, and `pi_mt5_or_elim` for `pi σ Q`: if moreover
  `live(B, +, A → E)` and `live(B, +, C → E)` are true, then `live(Bᵢ, +, E)` is true on every cell
  and `live(B, +, E)` is true. The record `(B, +, E)` comes from `∨E`; what needs proof is that `E`
  is not obstructed. A possible collision of `E` on a boundary `z ⊑ B` would reach, through
  Validity, a boundary `m ⊑ z` below a cell that carries `Live A` (or `Live C`); there the
  counterexample rule gives a possible `(m, -, A → E)`, which with the inherited `(m, +, A → E)`
  makes `coll(m, A → E)` and so `obs(B, A → E)` possible, against the truth of
  `live(B, +, A → E)` (`piOn_neg_false_of_live_imp`). The `Live` witness on every cell follows by
  downward heredity, and on a cover other than `{B}` Cover-Gluing over the cells concludes
  `(B, +, E)` as well (`piOn_mt5_gluing`). For `pi σ Q` the `∨E` instance on `B` exists only if,
  when `E` lies in `U(Σ, ∅)`, so do `A ∨ C`, `A → E` and `C → E`; `pi_mt5_or_elim` takes that as a
  hypothesis, which `Q = ∅` always meets. With `A ∨ C` only queried, `E` may still be `Live` through
  Scoped Cut on the cells and Cover-Gluing (`queried_or_elim_values`), which needs `B ⊓ B = B`, a
  law the algebra here does not state.

The model is decided by `wfs` (`IsWFM.fls_em`), so the proofs by contradiction below use no
excluded middle.
-/

namespace ULFormal.Pi

open ULFormal

/-! ## Falsity in a well-founded model -/

section WFM

variable {α : Type} {P : Program α} {M : Interp α}

/-- A false atom has, in each of its rules, a false positive premise or a true negative one: the
greatest unfounded set is unfounded. -/
theorem _root_.ULFormal.IsWFM.fls_rule (hM : IsWFM P M) {r : Rule α} (hr : r ∈ P)
    (h : M.fls r.head) : (∃ y ∈ r.pos, M.fls y) ∨ (∃ y ∈ r.neg, M.tru y) := by
  have hg := (fls_iff_of_fix hM.1 r.head).mp h
  rcases GUS_unfounded P M r.head hg r hr rfl with ⟨y, hy, hf | hu⟩ | hn
  · exact Or.inl ⟨y, hy, hf⟩
  · exact Or.inl ⟨y, hy, (fls_iff_of_fix hM.1 y).mpr hu⟩
  · exact Or.inr hn

/-- The head of a rule whose positive premises are not false and whose negative premises are not
true is not false. -/
theorem _root_.ULFormal.IsWFM.not_fls_of_rule (hM : IsWFM P M) {r : Rule α} (hr : r ∈ P)
    (hpos : ∀ y ∈ r.pos, ¬ M.fls y) (hneg : ∀ y ∈ r.neg, ¬ M.tru y) : ¬ M.fls r.head := by
  intro h
  rcases hM.fls_rule hr h with ⟨y, hy, hf⟩ | ⟨y, hy, ht⟩
  · exact hpos y hy hf
  · exact hneg y hy ht

/-- Falsity in the well-founded model is decided by `wfs`. -/
theorem _root_.ULFormal.IsWFM.fls_em [DecidableEq α] (hM : IsWFM P M) (x : α) :
    M.fls x ∨ ¬ M.fls x := by
  rw [hM.eq_wfsInterp]
  show x ∉ (wfs P).2 ∨ ¬ x ∉ (wfs P).2
  cases h : memB x (wfs P).2 with
  | true => exact Or.inr fun hn => hn (memB_iff.mp h)
  | false => exact Or.inl (memB_false.mp h)

theorem _root_.ULFormal.IsWFM.fls_of_not_not [DecidableEq α] (hM : IsWFM P M) {x : α}
    (h : ¬ ¬ M.fls x) : M.fls x :=
  (hM.fls_em x).resolve_right h

theorem _root_.ULFormal.IsWFM.not_fls_of_tru [DecidableEq α] (hM : IsWFM P M) {x : α} (h : M.tru x) :
    ¬ M.fls x :=
  hM.consistent x h

end WFM

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## Choices and rule instances -/

/-- A choice of an alternative per requirement, each alternative satisfying `Q`. -/
theorem exists_choice {α : Type} (Q : α → Prop) :
    ∀ {L : List (List (List α))}, (∀ alts ∈ L, ∃ alt ∈ alts, ∀ x ∈ alt, Q x) →
      ∃ ps ∈ choices L, ∀ x ∈ ps, Q x
  | [], _ => ⟨[], List.mem_singleton_self _, fun _ h => absurd h List.not_mem_nil⟩
  | alts :: rest, h => by
    obtain ⟨alt, halt, hq⟩ := h alts (List.mem_cons_self ..)
    obtain ⟨ps, hps, hq'⟩ := exists_choice Q (fun alts' h' => h alts' (List.mem_cons_of_mem _ h'))
    refine ⟨alt ++ ps, List.mem_flatMap.mpr ⟨alt, halt, List.mem_map.mpr ⟨ps, hps, rfl⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hq x hx
    · exact hq' x hx

omit [Ord N] in
/-- The premises of an instance whose requirements are single premises, all in `𝔅(Σ) × U`, are a
choice among its usable alternatives. -/
theorem mem_choices_each {Bs : List N} {U : List (Item N)} :
    ∀ {ps : List (Prem N)}, (∀ pr ∈ ps, pr.inRange Bs U = true) →
      ps ∈ choices ((each ps).map fun alts => alts.filter fun alt => alt.all (Prem.inRange Bs U))
  | [], _ => List.mem_singleton_self _
  | pr :: ps, h => by
    have hpr : [pr].all (Prem.inRange Bs U) = true := by
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact h pr (List.mem_cons_self ..)
    show pr :: ps ∈ choices (([[pr]].filter fun alt => alt.all (Prem.inRange Bs U)) ::
      (each ps).map fun alts => alts.filter fun alt => alt.all (Prem.inRange Bs U))
    have hf : List.filter (fun alt : List (Prem N) => alt.all (Prem.inRange Bs U)) [[pr]] = [[pr]] := by
      simp [hpr]
    rw [hf]
    exact List.mem_flatMap.mpr ⟨[pr], List.mem_singleton_self _, List.mem_map.mpr
      ⟨ps, mem_choices_each fun q hq => h q (List.mem_cons_of_mem _ hq), rfl⟩⟩

omit [Ord N] in
theorem Prem.inRange_of {Bs : List N} {U : List (Item N)} {pr : Prem N} (hb : pr.b ∈ Bs)
    (ha : pr.a ∈ U) : pr.inRange Bs U = true := by
  unfold Prem.inRange
  rw [memB_iff.mpr hb, memB_iff.mpr ha]
  rfl

omit [DecidableEq N] [Ord N] in
theorem Prem.recAtom_of_live {pr : Prem N} (h : pr.live = true) : pr.recAtom = pr.liveAtom := by
  cases pr with
  | mk b p a l =>
    cases h
    rfl

variable {σ : State N} {U : List (Item N)}

/-- The `rec` and `live` rules of an instance of `Π(Σ)` for a choice of its usable alternatives. -/
theorem instRules_mem {i : Inst N} (hi : i ∈ instances σ U) (hb : i.b ∈ σ.alg.bounds)
    (ha : i.a ∈ U) {ps : List (Prem N)} (hps : ps ∈ choices (i.usable σ.alg.bounds U)) :
    i.recRule ps ∈ piOn σ U ∧ i.liveRule ps ∈ piOn σ U :=
  ⟨mem_piOn.mpr (Or.inl ⟨i, hi, mem_instRules.mpr ⟨hb, ha, ps, hps, Or.inl rfl⟩⟩),
    mem_piOn.mpr (Or.inl ⟨i, hi, mem_instRules.mpr ⟨hb, ha, ps, hps, Or.inr rfl⟩⟩)⟩

theorem mem_instances_of_heredity {i : Inst N} (h : i ∈ heredityInsts σ.alg U) :
    i ∈ instances σ U := by
  unfold instances
  repeat rw [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))

theorem mem_instances_of_shape {i : Inst N} {a : Item N} (ha : a ∈ U) (h : i ∈ shapeInsts σ U a) :
    i ∈ instances σ U := by
  unfold instances
  repeat rw [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a, ha, h⟩))))))

theorem mem_instances_of_gluing {i : Inst N} (h : i ∈ gluingInsts σ.alg U) : i ∈ instances σ U := by
  unfold instances
  repeat rw [List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

/-- Downward heredity from `b` to `b' ⊑ b`, `b' ≠ b`. -/
theorem heredity_mem {b b' : N} {p : Pol} {a : Item N} (hb : b ∈ σ.alg.bounds)
    (hb' : b' ∈ σ.alg.bounds) (hr : σ.alg.refines b' b = true) (hne : b' ≠ b) (ha : a ∈ U) :
    (⟨b', p, a, each [R b p a]⟩ : Inst N) ∈ instances σ U := by
  apply mem_instances_of_heredity
  unfold heredityInsts
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨b', List.mem_filter.mpr ⟨hb', hr⟩, ?_⟩⟩
  have hd : decide (b' = b) = false := decide_eq_false hne
  rw [hd, Bool.cond_false]
  refine List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨p, ?_, rfl⟩⟩
  cases p
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- The instance of `∨` by cover for `A ∨ C` on `b` over the cells `cells`: `(b, +, A ∨ C)` from
`Live (Bᵢ, +, A)` or `Live (Bᵢ, +, C)` for every cell. -/
def orCoverInst (b : N) (x y : Item N) (cells : List N) : Inst N :=
  ⟨b, .pos, .or x y, cells.map fun c => [[L c .pos x], [L c .pos y]]⟩

/-- `Π(Σ)` holds the instance of `∨` by cover over every ⊆-minimal witnessed cover. -/
theorem orCoverInst_mem {b : N} {x y : Item N} {cells : List N} (hb : b ∈ σ.alg.bounds)
    (hor : Item.or x y ∈ U) (hcs : cells ∈ σ.alg.minimalCovers b) :
    orCoverInst b x y cells ∈ instances σ U := by
  apply mem_instances_of_shape hor
  show _ ∈ σ.alg.bounds.flatMap (fun b =>
      (σ.alg.minimalCovers b).map (fun cells =>
        (⟨b, .pos, .or x y, cells.map fun c => [[L c .pos x], [L c .pos y]]⟩ : Inst N)) ++
        [⟨b, .neg, .or x y, each [R b .neg x, R b .neg y]⟩]) ++ orElimInsts σ.alg.bounds U x y
  exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨cells, hcs, rfl⟩))⟩))

/-- `∨E` for `A ∨ C` and `E` on `b`. -/
theorem orElim_mem {b : N} {x y e : Item N} (hb : b ∈ σ.alg.bounds) (hor : Item.or x y ∈ U)
    (hxe : Item.imp x e ∈ U) (hye : Item.imp y e ∈ U) :
    (⟨b, .pos, e, each [L b .pos (.or x y), L b .pos (.imp x e), L b .pos (.imp y e)]⟩ : Inst N) ∈
      instances σ U := by
  apply mem_instances_of_shape hor
  show _ ∈ σ.alg.bounds.flatMap (fun b =>
      (σ.alg.minimalCovers b).map (fun cells =>
        (⟨b, .pos, .or x y, cells.map fun c => [[L c .pos x], [L c .pos y]]⟩ : Inst N)) ++
        [⟨b, .neg, .or x y, each [R b .neg x, R b .neg y]⟩]) ++ orElimInsts σ.alg.bounds U x y
  refine List.mem_append.mpr (Or.inr ?_)
  unfold orElimInsts
  refine List.mem_flatMap.mpr ⟨e, List.mem_filterMap.mpr ⟨.imp x e, hxe, ?_⟩,
    List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  simp only [decide_true, Bool.true_and, memB_iff.mpr hye, Bool.cond_true]

/-- The counterexample rule for `A → E` on `b`: `(b, -, A → E)` from the record `(b, -, E)` and
`Live (b, +, A)`. -/
theorem counterexample_mem {b : N} {x e : Item N} (hb : b ∈ σ.alg.bounds) (hxe : Item.imp x e ∈ U) :
    (⟨b, .neg, .imp x e, each [R b .neg e, L b .pos x]⟩ : Inst N) ∈ instances σ U := by
  apply mem_instances_of_shape hxe
  dsimp only [shapeInsts]
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨b, hb, List.mem_cons_self ..⟩))

/-- Cover-Gluing for `(b, p, a)` over a ⊆-minimal witnessed cover other than `{b}`. -/
theorem gluing_mem {b : N} {p : Pol} {a : Item N} {cells : List N} (hb : b ∈ σ.alg.bounds)
    (hcs : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b]) (ha : a ∈ U) :
    (⟨b, p, a, cells.map fun c => [[L c p a]]⟩ : Inst N) ∈ instances σ U := by
  apply mem_instances_of_gluing
  unfold gluingInsts
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨cells, hcs, ?_⟩⟩
  rw [decide_eq_false hne, Bool.cond_false]
  refine List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨p, ?_, rfl⟩⟩
  cases p
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- The `rec` and `live` rules of an instance belong to the stratified program `piOn₂ σ U₀ U` when
their premises lie over `U₀` if the conclusion does. -/
theorem instRules_mem₂ {U₀ : List (Item N)} {i : Inst N} (hi : i ∈ instances σ U)
    (hb : i.b ∈ σ.alg.bounds) (ha : i.a ∈ U) {ps : List (Prem N)}
    (hps : ps ∈ choices (i.usable σ.alg.bounds U)) (hlow : i.a ∈ U₀ → ∀ pr ∈ ps, pr.a ∈ U₀) :
    i.recRule ps ∈ piOn₂ σ U₀ U ∧ i.liveRule ps ∈ piOn₂ σ U₀ U := by
  obtain ⟨h1, h2⟩ := instRules_mem hi hb ha hps
  refine ⟨piOn₂_mem h1 fun hh y hy => ?_, piOn₂_mem h2 fun hh y hy => ?_⟩
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    rw [Prem.recAtom_item]
    exact hlow hh pr hpr
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    exact hlow hh pr hpr

/-- `U₀` is closed under `succs` within `U`: a successor in `U` of an item of `U₀` lies in `U₀`.
`U` itself is (`lowClosed_self`), and so is a closed `U(Σ, ∅)` within every `U(Σ, Q)`
(`lowClosed_univ`). Then a stratified rule whose premises are sub-items of its conclusion keeps its
instances over `U₀`. -/
def LowClosed (σ : State N) (U₀ U : List (Item N)) : Prop :=
  ∀ a ∈ U₀, ∀ b ∈ succs σ.alg σ.alg.allHandles a, b ∈ U → b ∈ U₀

theorem lowClosed_self : LowClosed σ U U := fun _ _ _ _ h => h

theorem lowClosed_univ (hc : universeClosed σ [] = true) : LowClosed σ (univ σ []) U :=
  fun a ha b hb _ => univ_closed hc a ha b hb

/-! ## Records, authority and obstruction in the model -/

section Model

variable {U₀ : List (Item N)} {M : Interp (PiAtom N)} (hM : IsWFM (piOn₂ σ U₀ U) M)
include hM

/-- An atom that is not false lies in `𝔅(Σ) × U`. -/
theorem piOn₂_range_of_not_fls {x : PiAtom N} (h : ¬ M.fls x) :
    x.bnd ∈ σ.alg.bounds ∧ x.item ∈ U := by
  obtain ⟨r, hr, hh⟩ := List.mem_map.mp (hM.derivable_of_not_fls h).mem_heads
  have := piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)
  rw [hh] at this
  exact this

theorem piOn₂_range_of_tru {x : PiAtom N} (h : M.tru x) : x.bnd ∈ σ.alg.bounds ∧ x.item ∈ U :=
  piOn₂_range_of_not_fls hM (hM.not_fls_of_tru h)

/-- A true `live(B, p, A)` has a true `rec(B, p, A)`. -/
theorem piOn₂_tru_record_of_live {b : N} {p : Pol} {a : Item N} (h : M.tru (.live b p a)) :
    M.tru (.record b p a) :=
  hM.tru_iff_derivable.mpr (piOn₂_record_of_live (hM.tru_iff_derivable.mp h) rfl)

/-- A true `live(B, p, A)` makes `obs(B, A)` false: every rule for it has `not obs(B, A)`. -/
theorem piOn₂_fls_obs_of_live {b : N} {p : Pol} {a : Item N} (h : M.tru (.live b p a)) :
    M.fls (.obs b a) := by
  obtain ⟨r, hr, hh, _, hneg⟩ := hM.rule_of_tru h
  exact hneg _ (by rw [piOn_live (piOn₂_sub hr) hh]; exact List.mem_singleton_self _)

/-- A false `obs(B, A)` makes `coll(B', A)` false for every `B' ⊑ B` of `𝔅(Σ)`. -/
theorem piOn₂_fls_coll_of_obs {b b' : N} {a : Item N} (h : M.fls (.obs b a))
    (hb : b ∈ σ.alg.bounds) (ha : a ∈ U) (hb' : b' ∈ σ.alg.bounds)
    (hr : σ.alg.refines b' b = true) : M.fls (.coll b' a) := by
  rcases hM.fls_rule (piOn₂_obs_mem hb hb' hr ha) h with ⟨y, hy, hf⟩ | ⟨y, hy, _⟩
  · rw [List.mem_singleton.mp hy] at hf
    exact hf
  · exact absurd hy List.not_mem_nil

/-- Under `TransOn`, a false `obs(B, A)` makes `obs(B', A)` false for every `B' ⊑ B` of `𝔅(Σ)`. -/
theorem piOn₂_fls_obs_down (htrans : σ.alg.TransOn) {b b' : N} {a : Item N}
    (h : M.fls (.obs b a)) (hb : b ∈ σ.alg.bounds) (ha : a ∈ U) (hb' : b' ∈ σ.alg.bounds)
    (hr : σ.alg.refines b' b = true) : M.fls (.obs b' a) := by
  apply mt1_unsupported_false hM
  intro r hr' hh
  obtain ⟨z, hz, hzb', hpos, _⟩ := piOn_obs (piOn₂_sub hr') hh
  refine Or.inl ⟨.coll z a, by rw [hpos]; exact List.mem_singleton_self _, ?_⟩
  exact piOn₂_fls_coll_of_obs hM h hb ha hz (htrans z hz b' hb' b hb hzb' hr)

/-- **Downward heredity of `Live` records.** Under `TransOn`, a true `live(B, p, A)` makes
`live(B', p, A)` true for every `B' ⊑ B` of `𝔅(Σ)`. -/
theorem piOn₂_live_down (htrans : σ.alg.TransOn) {b b' : N} {p : Pol} {a : Item N}
    (h : M.tru (.live b p a)) (hb' : b' ∈ σ.alg.bounds) (hr : σ.alg.refines b' b = true) :
    M.tru (.live b' p a) := by
  rcases Decidable.em (b' = b) with rfl | hne
  · exact h
  obtain ⟨hb, ha⟩ := piOn₂_range_of_tru hM h
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U) (ps := [R b p a])
    (fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact Prem.inRange_of hb ha)
  have hrule := (instRules_mem₂ (U₀ := U₀) (heredity_mem hb hb' hr hne ha (p := p)) hb' ha hps
    fun h0 pr hpr => by rw [List.mem_singleton.mp hpr]; exact h0).2
  refine hM.tru_of_rule hrule ?_ ?_
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact h
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact piOn₂_fls_obs_down hM htrans (piOn₂_fls_obs_of_live hM h) hb ha hb' hr

/-- A record that is not false makes the record of the same polarity on every `B' ⊑ B` of `𝔅(Σ)`
not false. -/
theorem piOn₂_record_not_fls_down {b b' : N} {p : Pol} {a : Item N}
    (h : ¬ M.fls (.record b p a)) (hb' : b' ∈ σ.alg.bounds) (hr : σ.alg.refines b' b = true) :
    ¬ M.fls (.record b' p a) := by
  rcases Decidable.em (b' = b) with rfl | hne
  · exact h
  obtain ⟨hb, ha⟩ := piOn₂_range_of_not_fls hM h
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U) (ps := [R b p a])
    (fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact Prem.inRange_of hb ha)
  have hrule := (instRules_mem₂ (U₀ := U₀) (heredity_mem hb hb' hr hne ha (p := p)) hb' ha hps
    fun h0 pr hpr => by rw [List.mem_singleton.mp hpr]; exact h0).1
  refine hM.not_fls_of_rule hrule ?_ (fun _ hz => absurd hz List.not_mem_nil)
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact h

/-- `coll(B, A)` is false when `rec(B, -, A)` is. -/
theorem piOn₂_fls_coll_of_neg {b : N} {a : Item N} (h : M.fls (.record b .neg a)) :
    M.fls (.coll b a) := by
  apply mt1_unsupported_false hM
  intro r hr hh
  refine Or.inl ⟨.record b .neg a, ?_, h⟩
  rw [(piOn_coll (piOn₂_sub hr) hh).1]
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- **A `Live` conditional blocks the exclusion of its consequent below a `Live` antecedent.** If
`live(B, +, A → E)` is true and `live(m, +, A)` is true on a boundary `m ⊑ B` of `𝔅(Σ)`, then
`rec(m, -, E)` is false. Otherwise the counterexample rule would make `rec(m, -, A → E)` not false;
with `rec(m, +, A → E)`, inherited from `B`, `coll(m, A → E)` and `obs(B, A → E)` would not be
false, while every rule for `live(B, +, A → E)` has `not obs(B, A → E)`. The counterexample rule
survives the stratification because `U₀` is closed under sub-items within `U`. -/
theorem piOn₂_neg_false_of_live_imp (hlow : LowClosed σ U₀ U) {b m : N} {x e : Item N}
    (himp : M.tru (.live b .pos (.imp x e))) (hm : m ∈ σ.alg.bounds)
    (hmb : σ.alg.refines m b = true) (hx : M.tru (.live m .pos x)) :
    M.fls (.record m .neg e) := by
  apply hM.fls_of_not_not
  intro hne
  obtain ⟨hb, hU⟩ := piOn₂_range_of_tru hM himp
  have heU : e ∈ U := (piOn₂_range_of_not_fls hM hne).2
  have hxU : x ∈ U := (piOn₂_range_of_tru hM hx).2
  -- the counterexample `(m, -, A → E)` is not false
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U) (ps := [R m .neg e, L m .pos x])
    (fun pr hpr => by
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact Prem.inRange_of hm heU
      · rw [List.mem_singleton.mp hpr]
        exact Prem.inRange_of hm hxU)
  have hrule := (instRules_mem₂ (U₀ := U₀) (counterexample_mem hm hU) hm hU hps
    fun h0 pr hpr => by
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact hlow (.imp x e) h0 e (List.mem_cons_of_mem _ (List.mem_singleton_self _)) heU
      · rw [List.mem_singleton.mp hpr]
        exact hlow (.imp x e) h0 x (List.mem_cons_self ..) hxU).1
  have hcex : ¬ M.fls (.record m .neg (.imp x e)) := by
    refine hM.not_fls_of_rule hrule ?_ (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hne
    · rw [List.mem_singleton.mp hz]
      exact hM.not_fls_of_tru hx
  -- the inherited `(m, +, A → E)` is not false
  have hpos : ¬ M.fls (.record m .pos (.imp x e)) :=
    piOn₂_record_not_fls_down hM (hM.not_fls_of_tru (piOn₂_tru_record_of_live hM himp)) hm hmb
  -- so `coll(m, A → E)` and `obs(B, A → E)` are not false
  have hcoll : ¬ M.fls (.coll m (.imp x e)) := by
    refine hM.not_fls_of_rule (piOn₂_coll_mem hm hU) ?_ (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hpos
    · rw [List.mem_singleton.mp hz]
      exact hcex
  have hobs : ¬ M.fls (.obs b (.imp x e)) := by
    refine hM.not_fls_of_rule (piOn₂_obs_mem hb hm hmb hU) ?_
      (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact hcoll
  exact hobs (piOn₂_fls_obs_of_live hM himp)

end Model

/-! ## MT-5 -/

section MT5

variable {U₀ : List (Item N)} {M : Interp (PiAtom N)}

/-- The instance of `∨` by cover over `cells` fires when every cell carries `Live A` or `Live C`:
the stratified program holds one of its `rec` rules, with a true body. -/
theorem piOn₂_orCover_fires (hM : IsWFM (piOn₂ σ U₀ U) M) (hlow : LowClosed σ U₀ U) {b : N}
    {x y : Item N} {cells : List N} (hb : b ∈ σ.alg.bounds) (hor : Item.or x y ∈ U)
    (hcs : cells ∈ σ.alg.minimalCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y)) :
    ∃ ps, (orCoverInst b x y cells).recRule ps ∈ piOn₂ σ U₀ U ∧
      ∀ z ∈ ((orCoverInst b x y cells).recRule ps).pos, M.tru z := by
  have hQ : ∀ alts ∈ (orCoverInst b x y cells).usable σ.alg.bounds U, ∃ alt ∈ alts, ∀ pr ∈ alt,
      pr.live = true ∧ M.tru pr.liveAtom ∧ (pr.a = x ∨ pr.a = y) := by
    intro alts halts
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp halts0
    rcases hcell c (by assumption) with h | h
    · obtain ⟨hc, hx⟩ := piOn₂_range_of_tru hM h
      refine ⟨[L c .pos x], List.mem_filter.mpr ⟨List.mem_cons_self .., ?_⟩, ?_⟩
      · simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact Prem.inRange_of hc hx
      · intro pr hpr
        rw [List.mem_singleton.mp hpr]
        exact ⟨rfl, h, Or.inl rfl⟩
    · obtain ⟨hc, hy⟩ := piOn₂_range_of_tru hM h
      refine ⟨[L c .pos y], List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩, ?_⟩
      · simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact Prem.inRange_of hc hy
      · intro pr hpr
        rw [List.mem_singleton.mp hpr]
        exact ⟨rfl, h, Or.inr rfl⟩
  obtain ⟨ps, hps, hall⟩ := exists_choice _ hQ
  have hlow' : (orCoverInst b x y cells).a ∈ U₀ → ∀ pr ∈ ps, pr.a ∈ U₀ := fun h0 pr hpr => by
    have hU : pr.a ∈ U := (piOn₂_range_of_tru hM (hall pr hpr).2.1).2
    rcases (hall pr hpr).2.2 with he | he
    · rw [he] at hU ⊢
      exact hlow (.or x y) h0 x (List.mem_cons_self ..) hU
    · rw [he] at hU ⊢
      exact hlow (.or x y) h0 y (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hU
  refine ⟨ps, (instRules_mem₂ (orCoverInst_mem hb hor hcs) hb hor hps hlow').1, ?_⟩
  intro z hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
  rw [Prem.recAtom_of_live (hall pr hpr).1]
  exact (hall pr hpr).2.1

/-- The instance of `∨` by cover over `cells` fires in `Π(Σ)`. -/
theorem piOn_orCover_fires (hM : IsWFM (piOn σ U) M) {b : N} {x y : Item N} {cells : List N}
    (hb : b ∈ σ.alg.bounds) (hor : Item.or x y ∈ U) (hcs : cells ∈ σ.alg.minimalCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y)) :
    ∃ ps, (orCoverInst b x y cells).recRule ps ∈ piOn σ U ∧
      ∀ z ∈ ((orCoverInst b x y cells).recRule ps).pos, M.tru z := by
  rw [← piOn₂_self σ U] at hM ⊢
  exact piOn₂_orCover_fires hM lowClosed_self hb hor hcs hcell

/-- **MT-5 (1) for the stratified program.** `piOn_mt5_base_change` for `piOn₂ σ U₀ U`, with `U₀`
closed under sub-items within `U`. -/
theorem piOn₂_mt5_base_change (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hdisj : σ.alg.DisjointBelow) (hstable : σ.alg.MeetStable)
    (hvalid : σ.alg.Valid) (hM : IsWFM (piOn₂ σ U₀ U) M) (hlow : LowClosed σ U₀ U) {b b' : N}
    {cells : List N} {x y : Item N} (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hb' : b' ∈ σ.alg.bounds)
    (hb'b : σ.alg.refines b' b = true) (hknown : ∀ c ∈ cells, (σ.alg.meet c b').known = true) :
    σ.alg.baseChange cells b' ≠ [] ∧
      (∀ m ∈ σ.alg.baseChange cells b', M.tru (.live m .pos x) ∨ M.tru (.live m .pos y)) ∧
      (∃ cs ∈ σ.alg.minimalCovers b', (∀ c ∈ cs, c ∈ σ.alg.baseChange cells b') ∧
        ∃ ps, (orCoverInst b' x y cs).recRule ps ∈ piOn₂ σ U₀ U ∧
          ∀ z ∈ ((orCoverInst b' x y cs).recRule ps).pos, M.tru z) ∧
      M.tru (.live b' .pos (.or x y)) := by
  obtain ⟨hb, horU⟩ := piOn₂_range_of_tru hM hor
  have hbounds : ∀ c ∈ cells, c ∈ σ.alg.bounds := fun c hc => by
    rcases hcell c hc with h | h
    · exact (piOn₂_range_of_tru hM h).1
    · exact (piOn₂_range_of_tru hM h).1
  have hbc : ∀ m ∈ σ.alg.baseChange cells b', M.tru (.live m .pos x) ∨ M.tru (.live m .pos y) := by
    intro m hm
    obtain ⟨c, hc, hcm⟩ := BoundaryAlgebra.mem_baseChange.mp hm
    have hcB := hbounds c hc
    have hmB := hin c hcB b' hb' m hcm
    have hmc := (hmeet c hcB b' hb' m hcm).1
    rcases hcell c hc with h | h
    · exact Or.inl (piOn₂_live_down hM htrans h hmB hmc)
    · exact Or.inr (piOn₂_live_down hM htrans h hmB hmc)
  refine ⟨BoundaryAlgebra.baseChange_ne_nil hvalid hin hmeet hdisj hb hcells hbounds hb' hb'b hknown,
    hbc, ?_, piOn₂_live_down hM htrans hor hb' hb'b⟩
  obtain ⟨cs0, hcs0, hsub0⟩ := hstable b hb cells hcells b' hb' hb'b hknown
  obtain ⟨cs, hcs, hsub⟩ := BoundaryAlgebra.exists_minimal_sub hcs0
  have hin' : ∀ c ∈ cs, c ∈ σ.alg.baseChange cells b' := fun c hc => hsub0 c (hsub c hc)
  exact ⟨cs, hcs, hin', piOn₂_orCover_fires hM hlow hb' horU hcs fun c hc => hbc c (hin' c hc)⟩

/-- **MT-5 (1) for `Π(Σ)`, downward heredity of cover-witnessed disjunction.** Let
`live(B, +, A ∨ C)` be true, grounded by a witnessed cover `{Bᵢ} ▷ B` whose every cell carries a
true `live(Bᵢ, +, A)` or `live(Bᵢ, +, C)`. For every sub-boundary `B' ⊑ B` of `𝔅(Σ)` whose overlap
with each cell is known, the base change `{Bᵢ ⊓ B' | Bᵢ known to overlap B'}`:
* has a cell;
* has a true `live(·, +, A)` or `live(·, +, C)` on each of its cells;
* contains a ⊆-minimal witnessed cover of `B'` whose instance of `∨` by cover has a `rec` rule of
  `Π(Σ)` with a true body, so it witnesses `B' ⊩⁺ (A ∨ C)`;

and `live(B', +, A ∨ C)` is true. -/
theorem piOn_mt5_base_change (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hdisj : σ.alg.DisjointBelow) (hstable : σ.alg.MeetStable)
    (hvalid : σ.alg.Valid) (hM : IsWFM (piOn σ U) M) {b b' : N} {cells : List N} {x y : Item N}
    (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hb' : b' ∈ σ.alg.bounds)
    (hb'b : σ.alg.refines b' b = true) (hknown : ∀ c ∈ cells, (σ.alg.meet c b').known = true) :
    σ.alg.baseChange cells b' ≠ [] ∧
      (∀ m ∈ σ.alg.baseChange cells b', M.tru (.live m .pos x) ∨ M.tru (.live m .pos y)) ∧
      (∃ cs ∈ σ.alg.minimalCovers b', (∀ c ∈ cs, c ∈ σ.alg.baseChange cells b') ∧
        ∃ ps, (orCoverInst b' x y cs).recRule ps ∈ piOn σ U ∧
          ∀ z ∈ ((orCoverInst b' x y cs).recRule ps).pos, M.tru z) ∧
      M.tru (.live b' .pos (.or x y)) := by
  rw [← piOn₂_self σ U] at hM ⊢
  exact piOn₂_mt5_base_change htrans hmeet hin hdisj hstable hvalid hM lowClosed_self hcells hcell
    hor hb' hb'b hknown

/-- `piOn_mt5_obs_false` for the stratified program. -/
theorem piOn₂_mt5_obs_false (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn₂ σ U₀ U) M) (hlow : LowClosed σ U₀ U) {b : N} {cells : List N}
    {x y e : Item N} (hb : b ∈ σ.alg.bounds) (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hxe : M.tru (.live b .pos (.imp x e))) (hye : M.tru (.live b .pos (.imp y e))) :
    M.fls (.obs b e) := by
  have hcoll : ∀ z ∈ σ.alg.bounds, σ.alg.refines z b = true → M.fls (.coll z e) := by
    intro z hz hzb
    obtain ⟨c, hc, m, hm⟩ := hvalid b hb cells hcells z hz hzb
    have hcB : c ∈ σ.alg.bounds := by
      rcases hcell c hc with h | h
      · exact (piOn₂_range_of_tru hM h).1
      · exact (piOn₂_range_of_tru hM h).1
    have hmB := hin z hz c hcB m hm
    obtain ⟨hmz, hmc⟩ := hmeet z hz c hcB m hm
    have hmb : σ.alg.refines m b = true := by
      rcases BoundaryAlgebra.mem_allCovers.mp hcells with rfl | hcov
      · rw [List.mem_singleton.mp hc] at hmc
        exact hmc
      · exact htrans m hmB c hcB b hb hmc (hbelow b hb cells hcov c hc)
    have hneg : M.fls (.record m .neg e) := by
      rcases hcell c hc with h | h
      · exact piOn₂_neg_false_of_live_imp hM hlow hxe hmB hmb
          (piOn₂_live_down hM htrans h hmB hmc)
      · exact piOn₂_neg_false_of_live_imp hM hlow hye hmB hmb
          (piOn₂_live_down hM htrans h hmB hmc)
    apply hM.fls_of_not_not
    intro hnc
    have hz' : ¬ M.fls (.record z .neg e) := fun hf => hnc (piOn₂_fls_coll_of_neg hM hf)
    exact piOn₂_record_not_fls_down hM hz' hmB hmz hneg
  apply mt1_unsupported_false hM
  intro r hr hh
  obtain ⟨z, hz, hzb, hpos, _⟩ := piOn_obs (piOn₂_sub hr) hh
  exact Or.inl ⟨.coll z e, by rw [hpos]; exact List.mem_singleton_self _, hcoll z hz hzb⟩

/-- Under Validity, a `Live` conditional `A → E` and a `Live` disjunction `A ∨ C` grounded by a
cover leave `E` unobstructed on `B`: every `coll(z, E)` with `z ⊑ B` is false, so `obs(B, E)` is. -/
theorem piOn_mt5_obs_false (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn σ U) M) {b : N} {cells : List N} {x y e : Item N}
    (hb : b ∈ σ.alg.bounds) (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hxe : M.tru (.live b .pos (.imp x e))) (hye : M.tru (.live b .pos (.imp y e))) :
    M.fls (.obs b e) := by
  rw [← piOn₂_self σ U] at hM
  exact piOn₂_mt5_obs_false htrans hmeet hin hbelow hvalid hM lowClosed_self hb hcells hcell hxe hye

/-- **MT-5 (2) for the stratified program.** `piOn_mt5_or_elim` for `piOn₂ σ U₀ U`, with `U₀`
closed under sub-items within `U`, when the `∨E` instance on `B` survives the stratification: if
`E` lies in `U₀`, so do `A ∨ C`, `A → E` and `C → E` (`hlowE`). -/
theorem piOn₂_mt5_or_elim (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn₂ σ U₀ U) M) (hlow : LowClosed σ U₀ U) {b : N} {cells : List N}
    {x y e : Item N} (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U)
    (hlowE : e ∈ U₀ → Item.or x y ∈ U₀ ∧ Item.imp x e ∈ U₀ ∧ Item.imp y e ∈ U₀) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) := by
  obtain ⟨hb, horU⟩ := piOn₂_range_of_tru hM hor
  have hxeU := (piOn₂_range_of_tru hM hxe).2
  have hyeU := (piOn₂_range_of_tru hM hye).2
  have hobs := piOn₂_mt5_obs_false htrans hmeet hin hbelow hvalid hM hlow hb hcells hcell hxe hye
  -- `∨E` on `B`
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U)
    (ps := [L b .pos (.or x y), L b .pos (.imp x e), L b .pos (.imp y e)])
    (fun pr hpr => by
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact Prem.inRange_of hb horU
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact Prem.inRange_of hb hxeU
      rw [List.mem_singleton.mp hpr]
      exact Prem.inRange_of hb hyeU)
  have hrule := (instRules_mem₂ (U₀ := U₀) (orElim_mem hb horU hxeU hyeU) hb he hps
    fun h0 pr hpr => by
      obtain ⟨h1, h2, h3⟩ := hlowE h0
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact h1
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact h2
      rw [List.mem_singleton.mp hpr]
      exact h3).2
  have hlive : M.tru (.live b .pos e) := by
    refine hM.tru_of_rule hrule ?_ ?_
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hor
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxe
      rw [List.mem_singleton.mp hz]
      exact hye
    · intro z hz
      rw [List.mem_singleton.mp hz]
      exact hobs
  refine ⟨fun c hc => ?_, hlive⟩
  rcases BoundaryAlgebra.mem_allCovers.mp hcells with rfl | hcov
  · rw [List.mem_singleton.mp hc]
    exact hlive
  · have hcB : c ∈ σ.alg.bounds := by
      rcases hcell c hc with h | h
      · exact (piOn₂_range_of_tru hM h).1
      · exact (piOn₂_range_of_tru hM h).1
    exact piOn₂_live_down hM htrans hlive hcB (hbelow b hb cells hcov c hc)

/-- **MT-5 (2) for `Π(Σ)`, soundness of `∨E` gluing.** Let `live(B, +, A ∨ C)` be true, grounded by
a witnessed cover `{Bᵢ} ▷ B` whose every cell carries a true `live(Bᵢ, +, A)` or `live(Bᵢ, +, C)`,
and let `live(B, +, A → E)` and `live(B, +, C → E)` be true, with `E` in the universe. Then every
cell acquires a true `live(Bᵢ, +, E)`, and `live(B, +, E)` is true. -/
theorem piOn_mt5_or_elim (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn σ U) M) {b : N} {cells : List N} {x y e : Item N}
    (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) := by
  rw [← piOn₂_self σ U] at hM
  exact piOn₂_mt5_or_elim htrans hmeet hin hbelow hvalid hM lowClosed_self hcells hcell hor hxe hye
    he fun _ => ⟨(piOn₂_range_of_tru hM hor).2, (piOn₂_range_of_tru hM hxe).2,
      (piOn₂_range_of_tru hM hye).2⟩

/-- **MT-5 (2), gluing, for the stratified program.** -/
theorem piOn₂_mt5_gluing (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn₂ σ U₀ U) M) (hlow : LowClosed σ U₀ U) {b : N} {cells : List N}
    {x y e : Item N} (hcells : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b])
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U)
    (hlowE : e ∈ U₀ → Item.or x y ∈ U₀ ∧ Item.imp x e ∈ U₀ ∧ Item.imp y e ∈ U₀) :
    ∃ ps, (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps ∈ piOn₂ σ U₀ U ∧
      ∀ z ∈ ((⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps).pos,
        M.tru z := by
  have hb := (piOn₂_range_of_tru hM hor).1
  have hlive := (piOn₂_mt5_or_elim htrans hmeet hin hbelow hvalid hM hlow
    (BoundaryAlgebra.allCovers_of_minimal hcells) hcell hor hxe hye he hlowE).1
  have hQ : ∀ alts ∈ (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).usable
      σ.alg.bounds U, ∃ alt ∈ alts, ∀ pr ∈ alt,
        pr.live = true ∧ M.tru pr.liveAtom ∧ pr.a = e := by
    intro alts halts
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp halts0
    have h := hlive c hc
    obtain ⟨hcB, _⟩ := piOn₂_range_of_tru hM h
    refine ⟨[L c .pos e], List.mem_filter.mpr ⟨List.mem_singleton_self _, ?_⟩, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact Prem.inRange_of hcB he
    · intro pr hpr
      rw [List.mem_singleton.mp hpr]
      exact ⟨rfl, h, rfl⟩
  obtain ⟨ps, hps, hall⟩ := exists_choice _ hQ
  refine ⟨ps, (instRules_mem₂ (gluing_mem hb hcells hne he) hb he hps
    fun h0 pr hpr => by rw [(hall pr hpr).2.2]; exact h0).1, ?_⟩
  intro z hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
  rw [Prem.recAtom_of_live (hall pr hpr).1]
  exact (hall pr hpr).2.1

/-- **MT-5 (2), gluing.** On a ⊆-minimal witnessed cover other than `{B}`, the `Live` witnesses
`B_i ⊩⁺ E` of `piOn_mt5_or_elim` fire the Cover-Gluing instance over the cells, which concludes
`(B, +, E)`. -/
theorem piOn_mt5_gluing (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn σ U) M) {b : N} {cells : List N} {x y e : Item N}
    (hcells : cells ∈ σ.alg.minimalCovers b) (hne : cells ≠ [b])
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) (he : e ∈ U) :
    ∃ ps, (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps ∈ piOn σ U ∧
      ∀ z ∈ ((⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).recRule ps).pos,
        M.tru z := by
  rw [← piOn₂_self σ U] at hM ⊢
  exact piOn₂_mt5_gluing htrans hmeet hin hbelow hvalid hM lowClosed_self hcells hne hcell hor hxe
    hye he fun _ => ⟨(piOn₂_range_of_tru hM hor).2, (piOn₂_range_of_tru hM hxe).2,
      (piOn₂_range_of_tru hM hye).2⟩

/-! ## MT-5 for `pi σ Q` -/

omit [DecidableEq N] [Ord N] in
theorem mem_addNew_left {α : Type} [DecidableEq α] : ∀ {x y : List α} {a : α}, a ∈ x → a ∈ addNew x y
  | _, [], _, h => h
  | x, b :: y, _, h => by
    unfold addNew
    cases memB b x
    · exact mem_addNew_left (List.mem_append.mpr (Or.inl h))
    · exact mem_addNew_left h

omit [DecidableEq N] [Ord N] in
theorem mem_addNew_right {α : Type} [DecidableEq α] : ∀ {x y : List α} {a : α}, a ∈ y → a ∈ addNew x y
  | _, [], _, h => absurd h List.not_mem_nil
  | x, b :: y, a, h => by
    unfold addNew
    rcases List.mem_cons.mp h with rfl | h
    · cases hb : memB a x
      · exact mem_addNew_left (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
      · exact mem_addNew_left (memB_iff.mp hb)
    · cases memB b x
      · exact mem_addNew_right h
      · exact mem_addNew_right h

/-- A closed universe holds the consequent of each conditional it holds. -/
theorem mem_univ_of_imp {Q : List (Item N)} (hc : universeClosed σ Q = true) {x e : Item N}
    (h : Item.imp x e ∈ univ σ Q) : e ∈ univ σ Q := by
  unfold universeClosed at hc
  apply subB_iff.mp hc
  unfold growU
  exact mem_addNew_right (List.mem_flatMap.mpr
    ⟨.imp x e, h, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)

/-- **MT-5 (1) for `pi σ Q`.** `piOn_mt5_base_change` for the stratified program over `U(Σ, ∅)`
and `U(Σ, Q)`; `U(Σ, ∅)` is closed, as `evalPi` checks, so `∨` by cover keeps its lower instances
(`lowClosed_univ`). -/
theorem pi_mt5_base_change {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn) (hdisj : σ.alg.DisjointBelow)
    (hstable : σ.alg.MeetStable) (hvalid : σ.alg.Valid) (hn : universeClosed σ [] = true)
    (hM : IsWFM (pi σ Q) M) {b b' : N}
    {cells : List N} {x y : Item N} (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hb' : b' ∈ σ.alg.bounds)
    (hb'b : σ.alg.refines b' b = true) (hknown : ∀ c ∈ cells, (σ.alg.meet c b').known = true) :
    σ.alg.baseChange cells b' ≠ [] ∧
      (∀ m ∈ σ.alg.baseChange cells b', M.tru (.live m .pos x) ∨ M.tru (.live m .pos y)) ∧
      (∃ cs ∈ σ.alg.minimalCovers b', (∀ c ∈ cs, c ∈ σ.alg.baseChange cells b') ∧
        ∃ ps, (orCoverInst b' x y cs).recRule ps ∈ pi σ Q ∧
          ∀ z ∈ ((orCoverInst b' x y cs).recRule ps).pos, M.tru z) ∧
      M.tru (.live b' .pos (.or x y)) :=
  piOn₂_mt5_base_change htrans hmeet hin hdisj hstable hvalid hM (lowClosed_univ hn) hcells hcell
    hor hb' hb'b hknown

/-- **MT-5 (2) for `pi σ Q`.** `piOn_mt5_or_elim` for the stratified program over `U(Σ, ∅)` and
`U(Σ, Q)`, which holds `E` when it is closed, as `evalPi` checks. Queries are evaluated above `Σ`:
when `E` lies in `U(Σ, ∅)`, the `∨E` instance on `B` exists only if `A ∨ C`, `A → E` and `C → E` lie
there too (`hlowE`), as they always do for `Q = ∅`. `pi_mt5_or_elim_full` (`ULFormal.Pi.MT5Q`)
drops that proviso for an algebra in which `B ⊓ B = B` and reflections are reflection items; without
`B ⊓ B = B` the statement fails in this translation (`meetNotSelf_values`). -/
theorem pi_mt5_or_elim {Q : List (Item N)} (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hn : universeClosed σ [] = true) (hclosed : universeClosed σ Q = true)
    (hM : IsWFM (pi σ Q) M) {b : N} {cells : List N}
    {x y e : Item N} (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e)))
    (hlowE : e ∈ univ σ [] →
      Item.or x y ∈ univ σ [] ∧ Item.imp x e ∈ univ σ [] ∧ Item.imp y e ∈ univ σ []) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) :=
  piOn₂_mt5_or_elim htrans hmeet hin hbelow hvalid hM (lowClosed_univ hn) hcells hcell hor hxe hye
    (mem_univ_of_imp hclosed (piOn₂_range_of_tru hM hxe).2) hlowE

end MT5

end ULFormal.Pi
