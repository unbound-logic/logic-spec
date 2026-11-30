import ULFormal.Pi.Cover

/-!
# MT-5 for `Π(Σ)`

`spec/metatheory.md` MT-5 read for the program `piOn σ U` of `spec/core.md` §5 item 14, and for
`pi σ Q`. A record `(B, +, A ∨ C)` is grounded by a witnessed cover `{Bᵢ} ▷ B` when every cell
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
  `(B, +, E)` as well (`piOn_mt5_gluing`).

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
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

theorem mem_instances_of_shape {i : Inst N} {a : Item N} (ha : a ∈ U) (h : i ∈ shapeInsts σ U a) :
    i ∈ instances σ U := by
  unfold instances
  repeat rw [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a, ha, h⟩))))

theorem mem_instances_of_gluing {i : Inst N} (h : i ∈ gluingInsts σ.alg U) : i ∈ instances σ U := by
  unfold instances
  repeat rw [List.mem_append]
  exact Or.inr h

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

/-! ## Records, authority and obstruction in the model -/

section Model

variable {M : Interp (PiAtom N)} (hM : IsWFM (piOn σ U) M)
include hM

/-- An atom that is not false lies in `𝔅(Σ) × U`. -/
theorem piOn_range_of_not_fls {x : PiAtom N} (h : ¬ M.fls x) : x.bnd ∈ σ.alg.bounds ∧ x.item ∈ U := by
  obtain ⟨r, hr, hh⟩ := List.mem_map.mp (hM.derivable_of_not_fls h).mem_heads
  have := piOn_atoms hr r.head (List.mem_cons_self ..)
  rw [hh] at this
  exact this

theorem piOn_range_of_tru {x : PiAtom N} (h : M.tru x) : x.bnd ∈ σ.alg.bounds ∧ x.item ∈ U :=
  piOn_range_of_not_fls hM (hM.not_fls_of_tru h)

/-- A true `live(B, p, A)` has a true `rec(B, p, A)`. -/
theorem piOn_tru_record_of_live {b : N} {p : Pol} {a : Item N} (h : M.tru (.live b p a)) :
    M.tru (.record b p a) :=
  hM.tru_iff_derivable.mpr (piOn_record_of_live (hM.tru_iff_derivable.mp h) rfl)

/-- A true `live(B, p, A)` makes `obs(B, A)` false: every rule for it has `not obs(B, A)`. -/
theorem piOn_fls_obs_of_live {b : N} {p : Pol} {a : Item N} (h : M.tru (.live b p a)) :
    M.fls (.obs b a) := by
  obtain ⟨r, hr, hh, _, hneg⟩ := hM.rule_of_tru h
  exact hneg _ (by rw [piOn_live hr hh]; exact List.mem_singleton_self _)

/-- A false `obs(B, A)` makes `coll(B', A)` false for every `B' ⊑ B` of `𝔅(Σ)`. -/
theorem piOn_fls_coll_of_obs {b b' : N} {a : Item N} (h : M.fls (.obs b a))
    (hb : b ∈ σ.alg.bounds) (ha : a ∈ U) (hb' : b' ∈ σ.alg.bounds)
    (hr : σ.alg.refines b' b = true) : M.fls (.coll b' a) := by
  rcases hM.fls_rule (piOn_obs_mem hb hb' hr ha) h with ⟨y, hy, hf⟩ | ⟨y, hy, _⟩
  · rw [List.mem_singleton.mp hy] at hf
    exact hf
  · exact absurd hy List.not_mem_nil

/-- Under `TransOn`, a false `obs(B, A)` makes `obs(B', A)` false for every `B' ⊑ B` of `𝔅(Σ)`. -/
theorem piOn_fls_obs_down (htrans : σ.alg.TransOn) {b b' : N} {a : Item N} (h : M.fls (.obs b a))
    (hb : b ∈ σ.alg.bounds) (ha : a ∈ U) (hb' : b' ∈ σ.alg.bounds)
    (hr : σ.alg.refines b' b = true) : M.fls (.obs b' a) := by
  apply mt1_unsupported_false hM
  intro r hr' hh
  obtain ⟨z, hz, hzb', hpos, _⟩ := piOn_obs hr' hh
  refine Or.inl ⟨.coll z a, by rw [hpos]; exact List.mem_singleton_self _, ?_⟩
  exact piOn_fls_coll_of_obs hM h hb ha hz (htrans z hz b' hb' b hb hzb' hr)

/-- **Downward heredity of `Live` records.** Under `TransOn`, a true `live(B, p, A)` makes
`live(B', p, A)` true for every `B' ⊑ B` of `𝔅(Σ)`. -/
theorem piOn_live_down (htrans : σ.alg.TransOn) {b b' : N} {p : Pol} {a : Item N}
    (h : M.tru (.live b p a)) (hb' : b' ∈ σ.alg.bounds) (hr : σ.alg.refines b' b = true) :
    M.tru (.live b' p a) := by
  rcases Decidable.em (b' = b) with rfl | hne
  · exact h
  obtain ⟨hb, ha⟩ := piOn_range_of_tru hM h
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U) (ps := [R b p a])
    (fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact Prem.inRange_of hb ha)
  have hrule := (instRules_mem (heredity_mem hb hb' hr hne ha (p := p)) hb' ha hps).2
  refine hM.tru_of_rule hrule ?_ ?_
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact h
  · intro z hz
    rw [List.mem_singleton.mp hz]
    exact piOn_fls_obs_down hM htrans (piOn_fls_obs_of_live hM h) hb ha hb' hr

/-- A record that is not false makes the record of the same polarity on every `B' ⊑ B` of `𝔅(Σ)`
not false. -/
theorem piOn_record_not_fls_down {b b' : N} {p : Pol} {a : Item N} (h : ¬ M.fls (.record b p a))
    (hb' : b' ∈ σ.alg.bounds) (hr : σ.alg.refines b' b = true) : ¬ M.fls (.record b' p a) := by
  rcases Decidable.em (b' = b) with rfl | hne
  · exact h
  obtain ⟨hb, ha⟩ := piOn_range_of_not_fls hM h
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U) (ps := [R b p a])
    (fun pr hpr => by rw [List.mem_singleton.mp hpr]; exact Prem.inRange_of hb ha)
  have hrule := (instRules_mem (heredity_mem hb hb' hr hne ha (p := p)) hb' ha hps).1
  refine hM.not_fls_of_rule hrule ?_ (fun _ hz => absurd hz List.not_mem_nil)
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact h

/-- `coll(B, A)` is false when `rec(B, -, A)` is. -/
theorem piOn_fls_coll_of_neg {b : N} {a : Item N} (h : M.fls (.record b .neg a)) :
    M.fls (.coll b a) := by
  apply mt1_unsupported_false hM
  intro r hr hh
  refine Or.inl ⟨.record b .neg a, ?_, h⟩
  rw [(piOn_coll hr hh).1]
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- **A `Live` conditional blocks the exclusion of its consequent below a `Live` antecedent.** If
`live(B, +, A → E)` is true and `live(m, +, A)` is true on a boundary `m ⊑ B` of `𝔅(Σ)`, then
`rec(m, -, E)` is false. Otherwise the counterexample rule would make `rec(m, -, A → E)` not false;
with `rec(m, +, A → E)`, inherited from `B`, `coll(m, A → E)` and `obs(B, A → E)` would not be
false, while every rule for `live(B, +, A → E)` has `not obs(B, A → E)`. -/
theorem piOn_neg_false_of_live_imp {b m : N} {x e : Item N}
    (himp : M.tru (.live b .pos (.imp x e))) (hm : m ∈ σ.alg.bounds)
    (hmb : σ.alg.refines m b = true) (hx : M.tru (.live m .pos x)) :
    M.fls (.record m .neg e) := by
  apply hM.fls_of_not_not
  intro hne
  obtain ⟨hb, hU⟩ := piOn_range_of_tru hM himp
  have heU : e ∈ U := (piOn_range_of_not_fls hM hne).2
  have hxU : x ∈ U := (piOn_range_of_tru hM hx).2
  -- the counterexample `(m, -, A → E)` is not false
  have hps := mem_choices_each (Bs := σ.alg.bounds) (U := U) (ps := [R m .neg e, L m .pos x])
    (fun pr hpr => by
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact Prem.inRange_of hm heU
      · rw [List.mem_singleton.mp hpr]
        exact Prem.inRange_of hm hxU)
  have hrule := (instRules_mem (counterexample_mem hm hU) hm hU hps).1
  have hcex : ¬ M.fls (.record m .neg (.imp x e)) := by
    refine hM.not_fls_of_rule hrule ?_ (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hne
    · rw [List.mem_singleton.mp hz]
      exact hM.not_fls_of_tru hx
  -- the inherited `(m, +, A → E)` is not false
  have hpos : ¬ M.fls (.record m .pos (.imp x e)) :=
    piOn_record_not_fls_down hM (hM.not_fls_of_tru (piOn_tru_record_of_live hM himp)) hm hmb
  -- so `coll(m, A → E)` and `obs(B, A → E)` are not false
  have hcoll : ¬ M.fls (.coll m (.imp x e)) := by
    refine hM.not_fls_of_rule (piOn_coll_mem hm hU) ?_ (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hpos
    · rw [List.mem_singleton.mp hz]
      exact hcex
  have hobs : ¬ M.fls (.obs b (.imp x e)) := by
    refine hM.not_fls_of_rule (piOn_obs_mem hb hm hmb hU) ?_ (fun _ hz => absurd hz List.not_mem_nil)
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact hcoll
  exact hobs (piOn_fls_obs_of_live hM himp)

end Model

/-! ## MT-5 -/

section MT5

variable {M : Interp (PiAtom N)}

/-- The instance of `∨` by cover over `cells` fires when every cell carries `Live A` or `Live C`:
`Π(Σ)` holds one of its `rec` rules, with a true body. -/
theorem piOn_orCover_fires (hM : IsWFM (piOn σ U) M) {b : N} {x y : Item N} {cells : List N}
    (hb : b ∈ σ.alg.bounds) (hor : Item.or x y ∈ U) (hcs : cells ∈ σ.alg.minimalCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y)) :
    ∃ ps, (orCoverInst b x y cells).recRule ps ∈ piOn σ U ∧
      ∀ z ∈ ((orCoverInst b x y cells).recRule ps).pos, M.tru z := by
  have hQ : ∀ alts ∈ (orCoverInst b x y cells).usable σ.alg.bounds U, ∃ alt ∈ alts, ∀ pr ∈ alt,
      pr.live = true ∧ M.tru pr.liveAtom := by
    intro alts halts
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp halts0
    rcases hcell c (by assumption) with h | h
    · obtain ⟨hc, hx⟩ := piOn_range_of_tru hM h
      refine ⟨[L c .pos x], List.mem_filter.mpr ⟨List.mem_cons_self .., ?_⟩, ?_⟩
      · simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact Prem.inRange_of hc hx
      · intro pr hpr
        rw [List.mem_singleton.mp hpr]
        exact ⟨rfl, h⟩
    · obtain ⟨hc, hy⟩ := piOn_range_of_tru hM h
      refine ⟨[L c .pos y], List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩, ?_⟩
      · simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact Prem.inRange_of hc hy
      · intro pr hpr
        rw [List.mem_singleton.mp hpr]
        exact ⟨rfl, h⟩
  obtain ⟨ps, hps, hall⟩ := exists_choice _ hQ
  refine ⟨ps, (instRules_mem (orCoverInst_mem hb hor hcs) hb hor hps).1, ?_⟩
  intro z hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
  rw [Prem.recAtom_of_live (hall pr hpr).1]
  exact (hall pr hpr).2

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
  obtain ⟨hb, horU⟩ := piOn_range_of_tru hM hor
  have hbounds : ∀ c ∈ cells, c ∈ σ.alg.bounds := fun c hc => by
    rcases hcell c hc with h | h
    · exact (piOn_range_of_tru hM h).1
    · exact (piOn_range_of_tru hM h).1
  have hbc : ∀ m ∈ σ.alg.baseChange cells b', M.tru (.live m .pos x) ∨ M.tru (.live m .pos y) := by
    intro m hm
    obtain ⟨c, hc, hcm⟩ := BoundaryAlgebra.mem_baseChange.mp hm
    have hcB := hbounds c hc
    have hmB := hin c hcB b' hb' m hcm
    have hmc := (hmeet c hcB b' hb' m hcm).1
    rcases hcell c hc with h | h
    · exact Or.inl (piOn_live_down hM htrans h hmB hmc)
    · exact Or.inr (piOn_live_down hM htrans h hmB hmc)
  refine ⟨BoundaryAlgebra.baseChange_ne_nil hvalid hin hmeet hdisj hb hcells hbounds hb' hb'b hknown,
    hbc, ?_, piOn_live_down hM htrans hor hb' hb'b⟩
  obtain ⟨cs0, hcs0, hsub0⟩ := hstable b hb cells hcells b' hb' hb'b hknown
  obtain ⟨cs, hcs, hsub⟩ := BoundaryAlgebra.exists_minimal_sub hcs0
  have hin' : ∀ c ∈ cs, c ∈ σ.alg.baseChange cells b' := fun c hc => hsub0 c (hsub c hc)
  exact ⟨cs, hcs, hin', piOn_orCover_fires hM hb' horU hcs fun c hc => hbc c (hin' c hc)⟩

/-- Under Validity, a `Live` conditional `A → E` and a `Live` disjunction `A ∨ C` grounded by a
cover leave `E` unobstructed on `B`: every `coll(z, E)` with `z ⊑ B` is false, so `obs(B, E)` is. -/
theorem piOn_mt5_obs_false (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hM : IsWFM (piOn σ U) M) {b : N} {cells : List N} {x y e : Item N}
    (hb : b ∈ σ.alg.bounds) (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hxe : M.tru (.live b .pos (.imp x e))) (hye : M.tru (.live b .pos (.imp y e))) :
    M.fls (.obs b e) := by
  have hcoll : ∀ z ∈ σ.alg.bounds, σ.alg.refines z b = true → M.fls (.coll z e) := by
    intro z hz hzb
    obtain ⟨c, hc, m, hm⟩ := hvalid b hb cells hcells z hz hzb
    have hcB : c ∈ σ.alg.bounds := by
      rcases hcell c hc with h | h
      · exact (piOn_range_of_tru hM h).1
      · exact (piOn_range_of_tru hM h).1
    have hmB := hin z hz c hcB m hm
    obtain ⟨hmz, hmc⟩ := hmeet z hz c hcB m hm
    have hmb : σ.alg.refines m b = true := by
      rcases BoundaryAlgebra.mem_allCovers.mp hcells with rfl | hcov
      · rw [List.mem_singleton.mp hc] at hmc
        exact hmc
      · exact htrans m hmB c hcB b hb hmc (hbelow b hb cells hcov c hc)
    have hneg : M.fls (.record m .neg e) := by
      rcases hcell c hc with h | h
      · exact piOn_neg_false_of_live_imp hM hxe hmB hmb (piOn_live_down hM htrans h hmB hmc)
      · exact piOn_neg_false_of_live_imp hM hye hmB hmb (piOn_live_down hM htrans h hmB hmc)
    apply hM.fls_of_not_not
    intro hnc
    have hz' : ¬ M.fls (.record z .neg e) := fun hf => hnc (piOn_fls_coll_of_neg hM hf)
    exact piOn_record_not_fls_down hM hz' hmB hmz hneg
  apply mt1_unsupported_false hM
  intro r hr hh
  obtain ⟨z, hz, hzb, hpos, _⟩ := piOn_obs hr hh
  exact Or.inl ⟨.coll z e, by rw [hpos]; exact List.mem_singleton_self _, hcoll z hz hzb⟩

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
  obtain ⟨hb, horU⟩ := piOn_range_of_tru hM hor
  have hxeU := (piOn_range_of_tru hM hxe).2
  have hyeU := (piOn_range_of_tru hM hye).2
  have hobs := piOn_mt5_obs_false htrans hmeet hin hbelow hvalid hM hb hcells hcell hxe hye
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
  have hrule := (instRules_mem (orElim_mem hb horU hxeU hyeU) hb he hps).2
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
      · exact (piOn_range_of_tru hM h).1
      · exact (piOn_range_of_tru hM h).1
    exact piOn_live_down hM htrans hlive hcB (hbelow b hb cells hcov c hc)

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
  have hb := (piOn_range_of_tru hM hor).1
  have hlive := (piOn_mt5_or_elim htrans hmeet hin hbelow hvalid hM
    (BoundaryAlgebra.allCovers_of_minimal hcells) hcell hor hxe hye he).1
  have hQ : ∀ alts ∈ (⟨b, .pos, e, cells.map fun c => [[L c .pos e]]⟩ : Inst N).usable
      σ.alg.bounds U, ∃ alt ∈ alts, ∀ pr ∈ alt, pr.live = true ∧ M.tru pr.liveAtom := by
    intro alts halts
    obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp halts0
    have h := hlive c hc
    obtain ⟨hcB, _⟩ := piOn_range_of_tru hM h
    refine ⟨[L c .pos e], List.mem_filter.mpr ⟨List.mem_singleton_self _, ?_⟩, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact Prem.inRange_of hcB he
    · intro pr hpr
      rw [List.mem_singleton.mp hpr]
      exact ⟨rfl, h⟩
  obtain ⟨ps, hps, hall⟩ := exists_choice _ hQ
  refine ⟨ps, (instRules_mem (gluing_mem hb hcells hne he) hb he hps).1, ?_⟩
  intro z hz
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
  rw [Prem.recAtom_of_live (hall pr hpr).1]
  exact (hall pr hpr).2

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

/-- **MT-5 (1) for `pi σ Q`.** `piOn_mt5_base_change` over `U(Σ, Q)`. -/
theorem pi_mt5_base_change {Q : List (Item N)} (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hin : σ.alg.MeetIn) (hdisj : σ.alg.DisjointBelow)
    (hstable : σ.alg.MeetStable) (hvalid : σ.alg.Valid) (hM : IsWFM (pi σ Q) M) {b b' : N}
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
  piOn_mt5_base_change htrans hmeet hin hdisj hstable hvalid hM hcells hcell hor hb' hb'b hknown

/-- **MT-5 (2) for `pi σ Q`.** `piOn_mt5_or_elim` over `U(Σ, Q)`, which holds `E` when it is closed,
as `evalPi` checks. -/
theorem pi_mt5_or_elim {Q : List (Item N)} (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hin : σ.alg.MeetIn) (hbelow : σ.alg.CellsBelow) (hvalid : σ.alg.Valid)
    (hclosed : universeClosed σ Q = true) (hM : IsWFM (pi σ Q) M) {b : N} {cells : List N}
    {x y e : Item N} (hcells : cells ∈ σ.alg.allCovers b)
    (hcell : ∀ c ∈ cells, M.tru (.live c .pos x) ∨ M.tru (.live c .pos y))
    (hor : M.tru (.live b .pos (.or x y))) (hxe : M.tru (.live b .pos (.imp x e)))
    (hye : M.tru (.live b .pos (.imp y e))) :
    (∀ c ∈ cells, M.tru (.live c .pos e)) ∧ M.tru (.live b .pos e) :=
  piOn_mt5_or_elim htrans hmeet hin hbelow hvalid hM hcells hcell hor hxe hye
    (mem_univ_of_imp hclosed (piOn_range_of_tru hM hxe).2)

end MT5

end ULFormal.Pi
