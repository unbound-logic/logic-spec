import ULFormal.Pi.MT9b

/-!
# Query conservativity for `Π(Σ)`

`spec/core.md` §5 item 14 evaluates queries above `Σ` (Atoms): when `Q` is not empty, a rule
instance whose conclusion lies in `U(Σ, ∅)` takes every premise from `U(Σ, ∅)` (`pi`,
`ULFormal.Pi.Program`). This file proves the property that stratification is for.

* **Splitting** — `wfs_split`, for any two programs: if `P` and `P'` have the same rules with heads
  in a set `L` of atoms, and the bodies of those rules lie in `L`, then every atom of `L` has the
  same well-founded value in `P` and `P'`. The proof follows the alternating fixpoint: `Γ` agrees
  on `L` when its arguments do (`gamma_split`, by `mem_gamma`), so does every stage of the chain of
  `Γ²` from `[]` (`chain_split`), and the chain settles at `afpTrue` (`chain_sub_afpTrue`,
  `afpTrue_sub_chain`).
* **The lower rules** — `piOn_lower` and `piOn_mono`: a rule of `piOn σ U` whose head and positive
  premises lie over a lower stratum `U₀ ⊆ U` is a rule of `piOn σ U₀`, and every rule of
  `piOn σ U₀` is a rule of `piOn σ U`. The first is a case analysis of the table of item 14: the
  item an instance is generated from is its conclusion or a premise with a single alternative
  (`instances_lower`).
* **Conservativity** — `pi_query_conservative`: when `U(Σ, Q)` is closed, as `evalPi` checks, every
  atom over an item of `U(Σ, ∅)` has the same well-founded value in `pi σ Q` and in `pi σ []`,
  whatever `Q` holds and whatever handles it names.
-/

namespace ULFormal

/-! ## Splitting the well-founded semantics -/

section Split

variable {α : Type} [DecidableEq α] {L : α → Prop} {P P' : Program α}

omit [DecidableEq α] in
/-- Derivations by the reduct `P^N` of an atom of `L` are derivations by `P'^N'` when the rules of
`P` with heads in `L` are rules of `P'` with bodies in `L`, and `N`, `N'` agree on `L`. -/
theorem derivable_split (h₁ : ∀ r ∈ P, L r.head → r ∈ P' ∧ ∀ y ∈ r.pos ++ r.neg, L y)
    {N N' : List α} (hN : ∀ a, L a → (a ∈ N ↔ a ∈ N')) {a : α} (h : Derivable P N a) :
    L a → Derivable P' N' a := by
  induction h with
  | rule r hr hA _ ih =>
    intro hL
    obtain ⟨hr', hbody⟩ := h₁ r hr hL
    refine .rule r hr' (fun b hb hbN => hA b hb ?_) fun b hb =>
      ih b hb (hbody b (List.mem_append_left _ hb))
    exact (hN b (hbody b (List.mem_append_right _ hb))).mpr hbN

variable (h₁ : ∀ r ∈ P, L r.head → r ∈ P' ∧ ∀ y ∈ r.pos ++ r.neg, L y)
  (h₂ : ∀ r ∈ P', L r.head → r ∈ P ∧ ∀ y ∈ r.pos ++ r.neg, L y)
include h₁ h₂

/-- `Γ_P` and `Γ_P'` agree on `L` when their arguments do. -/
theorem gamma_split {N N' : List α} (hN : ∀ a, L a → (a ∈ N ↔ a ∈ N')) :
    ∀ a, L a → (a ∈ gamma P N ↔ a ∈ gamma P' N') := fun a hL => by
  rw [mem_gamma, mem_gamma]
  exact ⟨fun h => derivable_split h₁ hN h hL,
    fun h => derivable_split h₂ (fun b hb => (hN b hb).symm) h hL⟩

/-- Every stage of the alternating fixpoint agrees on `L`. -/
theorem chain_split : ∀ i, ∀ a, L a → (a ∈ chain (gamma2 P) [] i ↔ a ∈ chain (gamma2 P') [] i)
  | 0 => fun _ _ => Iff.rfl
  | i + 1 => gamma_split h₁ h₂ (gamma_split h₁ h₂ (chain_split i))

omit h₁ h₂ in
/-- The stages of the chain of `Γ²` lie within its least fixpoint. -/
theorem chain_sub_afpTrue (P : Program α) : ∀ j, chain (gamma2 P) [] j ⊆ afpTrue P
  | 0 => List.nil_subset _
  | j + 1 => fun _ ha => (afpTrue_spec P).2 (gamma2_mono P _ _ (chain_sub_afpTrue P j) ha)

omit [DecidableEq α] h₁ h₂ in
theorem chain_add_sub {f : List α → List α} (hmono : ∀ x y, x ⊆ y → f x ⊆ f y) {i : Nat} :
    ∀ d, chain f [] i ⊆ chain f [] (i + d)
  | 0 => List.Subset.refl _
  | d + 1 => fun _ ha => chain_mono hmono (i + d) (chain_add_sub hmono d ha)

omit h₁ h₂ in
/-- From some stage on, the chain of `Γ²` holds its least fixpoint. -/
theorem afpTrue_sub_chain (P : Program α) :
    ∃ i, ∀ d, afpTrue P ⊆ chain (gamma2 P) [] (i + d) := by
  obtain ⟨i, _, hi⟩ := (afpTrue_spec P).1
  exact ⟨i, fun d => hi ▸ chain_add_sub (gamma2_mono P) d⟩

/-- The true atoms of the alternating fixpoint agree on `L`. -/
theorem afpTrue_split : ∀ a, L a → (a ∈ afpTrue P ↔ a ∈ afpTrue P') := fun a hL => by
  obtain ⟨i, hi⟩ := afpTrue_sub_chain P
  obtain ⟨i', hi'⟩ := afpTrue_sub_chain P'
  have e : i + i' = i' + i := Nat.add_comm i i'
  constructor
  · intro ha
    have h := (chain_split h₁ h₂ (i + i') a hL).mp (hi i' ha)
    exact chain_sub_afpTrue P' _ h
  · intro ha
    have h := hi' i ha
    rw [← e] at h
    exact chain_sub_afpTrue P _ ((chain_split h₁ h₂ (i + i') a hL).mpr h)

/-- **Splitting.** If `P` and `P'` have the same rules with heads in `L`, and the bodies of those
rules lie in `L`, the alternating fixpoints of `P` and `P'` agree on `L`: an atom of `L` is true,
and not false, in one exactly when it is in the other. -/
theorem wfs_split :
    (∀ a, L a → (a ∈ (wfs P).1 ↔ a ∈ (wfs P').1)) ∧
      (∀ a, L a → (a ∈ (wfs P).2 ↔ a ∈ (wfs P').2)) :=
  ⟨afpTrue_split h₁ h₂, gamma_split h₁ h₂ (afpTrue_split h₁ h₂)⟩

/-- **Splitting**, read in the well-founded models: an atom of `L` is true in the model of `P` exactly
when it is true in the model of `P'`, and false exactly when it is false there. -/
theorem isWFM_split {M M' : Interp α} (hM : IsWFM P M) (hM' : IsWFM P' M') {a : α} (hL : L a) :
    (M.tru a ↔ M'.tru a) ∧ (M.fls a ↔ M'.fls a) := by
  rw [hM.eq_wfsInterp, hM'.eq_wfsInterp]
  exact ⟨(wfs_split h₁ h₂).1 a hL, not_congr ((wfs_split h₁ h₂).2 a hL)⟩

/-- **Splitting**, read as truth values: an atom of `L` has the same `wfsValue` in `P` and `P'`. -/
theorem wfsValue_split {a : α} (hL : L a) : wfsValue P a = wfsValue P' a := by
  unfold wfsValue classify
  have h1 : memB a (wfs P).1 = memB a (wfs P').1 := by
    cases hb : memB a (wfs P').1
    · exact memB_false.mpr fun h => memB_false.mp hb (((wfs_split h₁ h₂).1 a hL).mp h)
    · exact memB_iff.mpr (((wfs_split h₁ h₂).1 a hL).mpr (memB_iff.mp hb))
  have h2 : memB a (wfs P).2 = memB a (wfs P').2 := by
    cases hb : memB a (wfs P').2
    · exact memB_false.mpr fun h => memB_false.mp hb (((wfs_split h₁ h₂).2 a hL).mp h)
    · exact memB_iff.mpr (((wfs_split h₁ h₂).2 a hL).mpr (memB_iff.mp hb))
  rw [h1, h2]

end Split

end ULFormal

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## The instances of a larger universe -/

section Mono

variable {U₀ U : List (Item N)} (hsub : ∀ a ∈ U₀, a ∈ U)
include hsub

omit [Ord N] in
theorem heredityInsts_mono (A : BoundaryAlgebra N) {i : Inst N} (hi : i ∈ heredityInsts A U₀) :
    i ∈ heredityInsts A U := by
  unfold heredityInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨b', hb', ?_⟩⟩
  revert hi
  cases decide (b' = b) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨a, hsub a ha, hi⟩
  · exact hi

omit [Ord N] in
theorem gluingInsts_mono (A : BoundaryAlgebra N) {i : Inst N} (hi : i ∈ gluingInsts A U₀) :
    i ∈ gluingInsts A U := by
  unfold gluingInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨cells, hc, hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨cells, hc, ?_⟩⟩
  revert hi
  cases decide (cells = [b]) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_flatMap.mpr ⟨a, hsub a ha, hi⟩
  · exact hi

end Mono

omit [Ord N] in
theorem mem_orElimInsts {Bs : List N} {U : List (Item N)} {x y : Item N} {i : Inst N} :
    i ∈ orElimInsts Bs U x y ↔ ∃ e, Item.imp x e ∈ U ∧ Item.imp y e ∈ U ∧ ∃ b ∈ Bs,
      i = ⟨b, .pos, e, each [L b .pos (.or x y), L b .pos (.imp x e), L b .pos (.imp y e)]⟩ := by
  unfold orElimInsts
  simp only [List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨e, ⟨it, hit, hsome⟩, b, hb, rfl⟩
    cases it with
    | imp x' e' =>
      dsimp only at hsome
      cases hx : decide (x' = x) <;> cases hm : memB (Item.imp y e') U <;>
        rw [hx, hm] at hsome <;> simp only [Bool.and_false, Bool.and_true,
          Bool.cond_false, Bool.cond_true, reduceCtorEq, Option.some.injEq] at hsome
      subst hsome
      have hx' := of_decide_eq_true hx
      subst hx'
      exact ⟨e', hit, memB_iff.mp hm, b, hb, rfl⟩
    | _ => simp only [reduceCtorEq] at hsome
  · rintro ⟨e, hxe, hye, b, hb, rfl⟩
    refine ⟨e, ⟨.imp x e, hxe, ?_⟩, b, hb, rfl⟩
    simp only [decide_true, Bool.true_and, memB_iff.mpr hye, Bool.cond_true]

/-! ## Single premises -/

omit [Ord N] in
/-- A requirement with one alternative of one premise `pr` puts `pr` in every choice. -/
theorem mem_of_single {i : Inst N} {Bs : List N} {U : List (Item N)} {ps : List (Prem N)}
    (hps : ps ∈ choices (i.usable Bs U)) {pr : Prem N} (h : [[pr]] ∈ i.reqs) : pr ∈ ps := by
  obtain ⟨alt, halt, hsub⟩ := choices_sub hps _ (List.mem_map_of_mem (f := fun alts =>
    alts.filter fun alt => alt.all (Prem.inRange Bs U)) h)
  rw [List.mem_singleton.mp (List.mem_filter.mp halt).1] at hsub
  exact hsub pr (List.mem_singleton_self _)

omit [DecidableEq N] [Ord N] in
theorem mem_each {pr : Prem N} {prs : List (Prem N)} (h : pr ∈ prs) : [[pr]] ∈ each prs :=
  List.mem_map_of_mem h

/-! ## The instances of a lower stratum -/

section Lower

variable {U₀ U : List (Item N)}

/-- The item an instance of the shape rules of `a` is generated from, `a`, is its conclusion or
a premise with a single alternative. -/
theorem shapeInsts_key {σ : State N} {a : Item N} {i : Inst N} (h : i ∈ shapeInsts σ U a) :
    i.a = a ∨ ∃ pr, [[pr]] ∈ i.reqs ∧ pr.a = a := by
  cases a with
  | flip x =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
    obtain ⟨b, _, p, _, rfl | rfl⟩ := h
    · exact Or.inl rfl
    · exact Or.inr ⟨_, mem_each (List.mem_singleton_self _), rfl⟩
  | and x y =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
    obtain ⟨b, _, rfl | rfl | rfl | rfl | rfl⟩ := h
    · exact Or.inl rfl
    · exact Or.inr ⟨_, mem_each (List.mem_singleton_self _), rfl⟩
    · exact Or.inr ⟨_, mem_each (List.mem_singleton_self _), rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
  | or x y =>
    simp only [shapeInsts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.mem_nil_iff, or_false] at h
    rcases h with ⟨b, _, ⟨cells, _, rfl⟩ | rfl⟩ | h
    · exact Or.inl rfl
    · exact Or.inl rfl
    · obtain ⟨e, _, _, b, _, rfl⟩ := mem_orElimInsts.mp h
      exact Or.inr ⟨_, mem_each (List.mem_cons_self ..), rfl⟩
  | imp x c =>
    simp only [shapeInsts, List.mem_append, List.mem_flatMap, List.mem_cons] at h
    rcases h with h | ⟨b, _, rfl | h⟩
    · unfold cutInsts at h
      obtain ⟨b1, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b2, _, h⟩ := List.mem_flatMap.mp h
      revert h
      cases σ.alg.meet b1 b2 with
      | overlap m =>
        intro h
        rw [List.mem_singleton.mp h]
        exact Or.inr ⟨_, mem_each (List.mem_cons_of_mem _ (List.mem_singleton_self _)), rfl⟩
      | _ => intro h; exact absurd h List.not_mem_nil
    · exact Or.inl rfl
    · revert h
      cases c with
      | bot =>
        intro h
        rw [List.mem_singleton.mp h]
        exact Or.inr ⟨_, mem_each (List.mem_singleton_self _), rfl⟩
      | _ => intro h; exact absurd h List.not_mem_nil
  | quant k d body =>
    simp only [shapeInsts, List.mem_flatMap] at h
    obtain ⟨b, _, h⟩ := h
    unfold quantInsts at h
    cases k with
    | all =>
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
        List.mem_nil_iff, or_false] at h
      rcases h with ⟨w, _, rfl | rfl⟩ | h
      · exact Or.inr ⟨_, mem_each (List.mem_cons_self ..), rfl⟩
      · exact Or.inl rfl
      · revert h
        cases (memB d σ.closed && !decide (d = σ.alg.bot)) <;>
          simp only [Bool.cond_true, Bool.cond_false, List.mem_singleton, List.not_mem_nil] <;>
          intro h
        · exact absurd h id
        · rw [h]; exact Or.inl rfl
    | ex =>
      simp only [List.mem_append, List.mem_map] at h
      rcases h with ⟨w, _, rfl⟩ | h
      · exact Or.inl rfl
      · revert h
        cases (memB d σ.closed && !decide (d = σ.alg.bot)) <;>
          simp only [Bool.cond_true, Bool.cond_false, List.mem_singleton, List.not_mem_nil] <;>
          intro h
        · exact absurd h id
        · rw [h]; exact Or.inl rfl
  | quantC k d body δ =>
    simp only [shapeInsts, List.mem_flatMap] at h
    obtain ⟨b, _, h⟩ := h
    unfold quantInsts at h
    cases k with
    | all =>
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
        List.mem_nil_iff, or_false] at h
      rcases h with ⟨w, _, rfl | rfl⟩ | h
      · exact Or.inr ⟨_, mem_each (List.mem_cons_self ..), rfl⟩
      · exact Or.inl rfl
      · revert h
        cases (memB d σ.closed && !decide (d = σ.alg.bot)) <;>
          simp only [Bool.cond_true, Bool.cond_false, List.mem_singleton, List.not_mem_nil] <;>
          intro h
        · exact absurd h id
        · rw [h]; exact Or.inl rfl
    | ex =>
      simp only [List.mem_append, List.mem_map] at h
      rcases h with ⟨w, _, rfl⟩ | h
      · exact Or.inl rfl
      · revert h
        cases (memB d σ.closed && !decide (d = σ.alg.bot)) <;>
          simp only [Bool.cond_true, Bool.cond_false, List.mem_singleton, List.not_mem_nil] <;>
          intro h
        · exact absurd h id
        · rw [h]; exact Or.inl rfl
  | _ => exact absurd h List.not_mem_nil

omit [DecidableEq N] [Ord N] in
theorem mem_cond_of {α : Type} {c : Bool} {x y : List α} {a : α} (h : a ∈ cond c x y) :
    a ∈ x ∨ a ∈ y := by
  cases c
  · exact Or.inr h
  · exact Or.inl h

/-- The item an instance of the `≈` rules of `a` is generated from, `a`, is its conclusion or a
premise with a single alternative. -/
theorem equivInsts_key {A : BoundaryAlgebra N} {a : Item N} {i : Inst N}
    (h : i ∈ equivInsts A U a) : i.a = a ∨ ∃ pr, [[pr]] ∈ i.reqs ∧ pr.a = a := by
  cases a with
  | equiv d l r =>
    dsimp only [equivInsts] at h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · cases l with
      | fvar hd =>
        rcases mem_cond_of h with h | h
        · rw [List.mem_singleton.mp h]; exact Or.inl rfl
        · exact absurd h List.not_mem_nil
      | bvar _ => exact absurd h List.not_mem_nil
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨_, mem_each (List.mem_singleton_self _), rfl⟩
    · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨_, mem_each (List.mem_cons_self ..), rfl⟩
    · revert h
      cases decide (l = r) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro h
      · unfold congruenceInsts at h
        obtain ⟨it, _, h⟩ := List.mem_flatMap.mp h
        cases it with
        | atom rel roles =>
          rcases mem_cond_of h with h | h
          · obtain ⟨rs, _, h⟩ := List.mem_flatMap.mp h
            obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
            exact Or.inr ⟨_, mem_each (List.mem_cons_self ..), rfl⟩
          · exact absurd h List.not_mem_nil
        | _ => exact absurd h List.not_mem_nil
      · exact absurd h List.not_mem_nil
  | _ => exact absurd h List.not_mem_nil

/-- An instance of the `≈` rules over `U` whose single premises lie in `U₀` is one over `U₀`. -/
theorem equivInsts_lower {A : BoundaryAlgebra N} {a : Item N} {i : Inst N}
    (h : i ∈ equivInsts A U a) (hs : ∀ pr, [[pr]] ∈ i.reqs → pr.a ∈ U₀) :
    i ∈ equivInsts A U₀ a := by
  cases a with
  | equiv d l r =>
    dsimp only [equivInsts] at h ⊢
    simp only [List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      have hv := hs _ (mem_each (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨v, List.mem_filterMap.mpr
        ⟨.equiv d r v, hv, ?_⟩, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))
      simp only [decide_true, Bool.and_self, Bool.cond_true]
    · refine Or.inr ?_
      revert h
      cases decide (l = r) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro h
      · unfold congruenceInsts at h ⊢
        obtain ⟨it, _, h⟩ := List.mem_flatMap.mp h
        have h' := h
        cases it with
        | atom rel roles =>
          rcases mem_cond_of h with h | h
          · obtain ⟨rs, _, h⟩ := List.mem_flatMap.mp h
            obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
            exact List.mem_flatMap.mpr ⟨.atom rel roles,
              hs _ (mem_each (List.mem_cons_of_mem _ (List.mem_singleton_self _))), h'⟩
          · exact absurd h List.not_mem_nil
        | _ => exact absurd h List.not_mem_nil
      · exact h
  | _ => exact h

/-- An instance of the shape rules over `U` whose single premises lie in `U₀` is one over `U₀`. -/
theorem shapeInsts_lower {σ : State N} {a : Item N} {i : Inst N} (h : i ∈ shapeInsts σ U a)
    (hs : ∀ pr, [[pr]] ∈ i.reqs → pr.a ∈ U₀) : i ∈ shapeInsts σ U₀ a := by
  cases a with
  | or x y =>
    simp only [shapeInsts, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨e, _, _, b, hb, rfl⟩ := mem_orElimInsts.mp h
      exact Or.inr (mem_orElimInsts.mpr ⟨e,
        hs _ (mem_each (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
        hs _ (mem_each (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_singleton_self _)))), b, hb, rfl⟩)
  | _ => exact h

omit [Ord N] in
theorem heredityInsts_lower {A : BoundaryAlgebra N} {i : Inst N} (hi : i ∈ heredityInsts A U)
    (ha : i.a ∈ U₀) : i ∈ heredityInsts A U₀ := by
  unfold heredityInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨b', hb', ?_⟩⟩
  revert hi
  cases decide (b' = b) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  · exact hi

omit [Ord N] in
theorem gluingInsts_lower {A : BoundaryAlgebra N} {i : Inst N} (hi : i ∈ gluingInsts A U)
    (ha : i.a ∈ U₀) : i ∈ gluingInsts A U₀ := by
  unfold gluingInsts at hi ⊢
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨cells, hc, hi⟩ := List.mem_flatMap.mp hi
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨cells, hc, ?_⟩⟩
  revert hi
  cases decide (cells = [b]) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro hi
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  · exact hi

/-- **The lower instances.** An instance over `U` whose conclusion and single premises lie in `U₀`
is an instance over `U₀`: the item it is generated from is one of them (`shapeInsts_key`,
`equivInsts_key`), and the instances that read `U` otherwise (`∨E`, `≈` transitivity, congruence)
read it at their single premises. -/
theorem instances_lower {σ : State N} {i : Inst N} (hi : i ∈ instances σ U)
    (hs : ∀ pr, [[pr]] ∈ i.reqs → pr.a ∈ U₀) (ha : i.a ∈ U₀) : i ∈ instances σ U₀ := by
  unfold instances at hi ⊢
  simp only [List.mem_append] at hi ⊢
  rcases hi with hi | hi
  rotate_left
  · exact Or.inr hi
  refine Or.inl ?_
  rcases hi with hi | hi
  rotate_left
  · exact Or.inr hi
  refine Or.inl ?_
  rcases hi with (((((hi | hi) | hi) | hi) | hi) | hi) | hi
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (heredityInsts_lower hi ha)))))
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    have haU : a ∈ U₀ := by
      rcases shapeInsts_key hi with he | ⟨pr, hpr, he⟩
      · rw [← he]; exact ha
      · rw [← he]; exact hs pr hpr
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a, haU, shapeInsts_lower hi hs⟩))))
  · exact Or.inl (Or.inl (Or.inr hi))
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    have haU : a ∈ U₀ := by
      rcases equivInsts_key hi with he | ⟨pr, hpr, he⟩
      · rw [← he]; exact ha
      · rw [← he]; exact hs pr hpr
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a, haU, equivInsts_lower hi hs⟩))
  · exact Or.inr (gluingInsts_lower hi ha)

/-- **The lower rules.** A rule of `piOn σ U` whose head and positive premises lie over `U₀` is a
rule of `piOn σ U₀`. -/
theorem piOn_lower {σ : State N} {r : Rule (PiAtom N)} (hr : r ∈ piOn σ U)
    (hh : r.head.item ∈ U₀) (hpos : ∀ y ∈ r.pos, y.item ∈ U₀) : r ∈ piOn σ U₀ := by
  rcases mem_piOn.mp hr with ⟨i, hi, hr⟩ | hr | hr
  · obtain ⟨hb, _, ps, hps, hr'⟩ := mem_instRules.mp hr
    have hia : i.a ∈ U₀ := by rcases hr' with rfl | rfl <;> exact hh
    have hps₀ : ∀ pr ∈ ps, pr.a ∈ U₀ := fun pr hpr => by
      rcases hr' with rfl | rfl
      · have h := hpos _ (List.mem_map_of_mem (f := Prem.recAtom) hpr)
        rwa [Prem.recAtom_item] at h
      · exact hpos _ (List.mem_map_of_mem (f := Prem.liveAtom) hpr)
    have hps' : ps ∈ choices (i.usable σ.alg.bounds U₀) := by
      have h := choices_filter_all (g := Prem.inRange σ.alg.bounds U₀) i.reqs hps fun pr hpr => by
        unfold Prem.inRange
        rw [memB_iff.mpr (inRange_of_mem_choices hps pr hpr).1, memB_iff.mpr (hps₀ pr hpr)]
        rfl
      exact choices_filter_mono (fun alt h => (Bool.and_eq_true _ _ ▸ h).2) i.reqs h
    have hs : ∀ pr, [[pr]] ∈ i.reqs → pr.a ∈ U₀ := fun pr h => hps₀ pr (mem_of_single hps h)
    exact mem_piOn.mpr (Or.inl ⟨i, instances_lower hi hs hia, mem_instRules.mpr
      ⟨hb, hia, ps, hps', hr'⟩⟩)
  · obtain ⟨b, hb, a, _, rfl⟩ := mem_collRules.mp hr
    exact mem_piOn.mpr (Or.inr (Or.inl (mem_collRules.mpr ⟨b, hb, a, hh, rfl⟩)))
  · obtain ⟨b, hb, a, _, b', hb', hbb, rfl⟩ := mem_obsRules.mp hr
    exact mem_piOn.mpr (Or.inr (Or.inr (mem_obsRules.mpr ⟨b, hb, a, hh, b', hb', hbb, rfl⟩)))

end Lower

/-! ## The rules of a larger universe -/

section Mono

variable {U₀ U : List (Item N)} (hsub : ∀ a ∈ U₀, a ∈ U)
include hsub

omit [Ord N] in
theorem orElimInsts_mono {Bs : List N} {x y : Item N} {i : Inst N}
    (hi : i ∈ orElimInsts Bs U₀ x y) : i ∈ orElimInsts Bs U x y := by
  obtain ⟨e, hxe, hye, b, hb, rfl⟩ := mem_orElimInsts.mp hi
  exact mem_orElimInsts.mpr ⟨e, hsub _ hxe, hsub _ hye, b, hb, rfl⟩

theorem shapeInsts_mono {σ : State N} {a : Item N} {i : Inst N} (h : i ∈ shapeInsts σ U₀ a) :
    i ∈ shapeInsts σ U a := by
  cases a with
  | or x y =>
    simp only [shapeInsts, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (orElimInsts_mono hsub h)
  | _ => exact h

theorem equivInsts_mono {A : BoundaryAlgebra N} {a : Item N} {i : Inst N}
    (h : i ∈ equivInsts A U₀ a) : i ∈ equivInsts A U a := by
  cases a with
  | equiv d l r =>
    dsimp only [equivInsts] at h ⊢
    simp only [List.mem_append] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      obtain ⟨it, hit, hsome⟩ := List.mem_filterMap.mp hv
      exact Or.inl (Or.inr (List.mem_flatMap.mpr
        ⟨v, List.mem_filterMap.mpr ⟨it, hsub _ hit, hsome⟩, h⟩))
    · refine Or.inr ?_
      revert h
      cases decide (l = r) <;> simp only [Bool.cond_true, Bool.cond_false] <;> intro h
      · unfold congruenceInsts at h ⊢
        obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
        exact List.mem_flatMap.mpr ⟨it, hsub _ hit, h⟩
      · exact h
  | _ => exact h

theorem instances_mono {σ : State N} {i : Inst N} (hi : i ∈ instances σ U₀) :
    i ∈ instances σ U := by
  unfold instances at hi ⊢
  simp only [List.mem_append] at hi ⊢
  rcases hi with hi | hi
  rotate_left
  · exact Or.inr hi
  refine Or.inl ?_
  rcases hi with hi | hi
  rotate_left
  · exact Or.inr hi
  refine Or.inl ?_
  rcases hi with (((((hi | hi) | hi) | hi) | hi) | hi) | hi
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (heredityInsts_mono hsub _ hi)))))
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr
      ⟨a, hsub a ha, shapeInsts_mono hsub hi⟩))))
  · exact Or.inl (Or.inl (Or.inr hi))
  · obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨a, hsub a ha, equivInsts_mono hsub hi⟩))
  · exact Or.inr (gluingInsts_mono hsub _ hi)

omit [Ord N] in
theorem instRules_mono {Bs : List N} {i : Inst N} {r : Rule (PiAtom N)}
    (h : r ∈ instRules Bs U₀ i) : r ∈ instRules Bs U i := by
  obtain ⟨hb, ha, ps, hps, hr⟩ := mem_instRules.mp h
  refine mem_instRules.mpr ⟨hb, hsub _ ha, ps, choices_filter_mono (fun alt halt => ?_) i.reqs hps,
    hr⟩
  refine List.all_eq_true.mpr fun pr hpr => ?_
  have h := List.all_eq_true.mp halt pr hpr
  unfold Prem.inRange at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, memB_iff.mpr (hsub _ (memB_iff.mp h.2))⟩

/-- **The rules of a larger universe.** Every rule of `piOn σ U₀` is a rule of `piOn σ U` when
`U₀ ⊆ U`. -/
theorem piOn_mono {σ : State N} {r : Rule (PiAtom N)} (hr : r ∈ piOn σ U₀) : r ∈ piOn σ U := by
  rcases mem_piOn.mp hr with ⟨i, hi, hr⟩ | hr | hr
  · exact mem_piOn.mpr (Or.inl ⟨i, instances_mono hsub hi, instRules_mono hsub hr⟩)
  · obtain ⟨b, hb, a, ha, rfl⟩ := mem_collRules.mp hr
    exact mem_piOn.mpr (Or.inr (Or.inl (mem_collRules.mpr ⟨b, hb, a, hsub a ha, rfl⟩)))
  · obtain ⟨b, hb, a, ha, b', hb', hbb, rfl⟩ := mem_obsRules.mp hr
    exact mem_piOn.mpr (Or.inr (Or.inr (mem_obsRules.mpr ⟨b, hb, a, hsub a ha, b', hb', hbb, rfl⟩)))

end Mono

/-! ## Query conservativity -/

section Conservative

variable {σ : State N} {Q : List (Item N)}

/-- **The rules over `U(Σ, ∅)`.** When `U(Σ, Q)` is closed, a rule whose head lies over `U(Σ, ∅)` is
a rule of `pi σ Q` exactly when it is a rule of `pi σ []`. -/
theorem pi_lower_iff (hc : universeClosed σ Q = true) {r : Rule (PiAtom N)}
    (hh : r.head.item ∈ univ σ []) : r ∈ pi σ Q ↔ r ∈ pi σ [] := by
  rw [pi_nil]
  constructor
  · intro hr
    obtain ⟨hr, hlow⟩ := mem_piOn₂_iff.mp hr
    exact piOn_lower hr hh (hlow hh)
  · intro hr
    exact piOn₂_mem (piOn_mono (univ_nil_sub hc) hr) fun _ y hy =>
      (piOn_atoms hr y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).2

/-- The hypotheses of `wfs_split` for `pi σ Q` and `pi σ []` on the atoms over `U(Σ, ∅)`. -/
theorem pi_split (hc : universeClosed σ Q = true) :
    (∀ r ∈ pi σ Q, r.head.item ∈ univ σ [] →
        r ∈ pi σ [] ∧ ∀ y ∈ r.pos ++ r.neg, y.item ∈ univ σ []) ∧
      (∀ r ∈ pi σ [], r.head.item ∈ univ σ [] →
        r ∈ pi σ Q ∧ ∀ y ∈ r.pos ++ r.neg, y.item ∈ univ σ []) :=
  ⟨fun _ hr hh => ⟨(pi_lower_iff hc hh).mp hr, piOn₂_lower hr hh⟩,
    fun _ hr hh => ⟨(pi_lower_iff hc hh).mpr hr,
      fun y hy => (piOn_atoms (pi_sub hr) y (List.mem_cons_of_mem _ hy)).2⟩⟩

/-- **Query conservativity** (item 14). When `U(Σ, Q)` is closed, as `evalPi` checks, every atom
over an item of `U(Σ, ∅)` has the same well-founded value in `pi σ Q` as in `pi σ []`: a query
changes no record, authority, `Collision` or obstruction of a slot of `Σ`, whatever it holds and
whatever handles it names. -/
theorem pi_query_conservative (hc : universeClosed σ Q = true) {x : PiAtom N}
    (hx : x.item ∈ univ σ []) : wfsValue (pi σ Q) x = wfsValue (pi σ []) x :=
  wfsValue_split (L := fun y : PiAtom N => y.item ∈ univ σ []) (pi_split hc).1 (pi_split hc).2 hx

/-- **Query conservativity**, read in the well-founded models of `pi σ Q` and `pi σ []`. -/
theorem pi_query_conservative_model (hc : universeClosed σ Q = true)
    {M M' : Interp (PiAtom N)} (hM : IsWFM (pi σ Q) M) (hM' : IsWFM (pi σ []) M') {x : PiAtom N}
    (hx : x.item ∈ univ σ []) : (M.tru x ↔ M'.tru x) ∧ (M.fls x ↔ M'.fls x) :=
  isWFM_split (L := fun y : PiAtom N => y.item ∈ univ σ []) (pi_split hc).1 (pi_split hc).2 hM hM'
    hx

end Conservative

end ULFormal.Pi
