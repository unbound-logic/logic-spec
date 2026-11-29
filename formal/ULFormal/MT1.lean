import ULFormal.AltFixpoint

/-!
# MT-1 for finite ground normal programs

`spec/metatheory.md` MT-1 states three properties of the well-founded model of `Π(Σ)`; its proof
sketch rests on `Π(Σ)` being a finite ground normal program in which negation occurs only through
`obs`. This file proves the three properties for every finite ground normal program; reading them
for `Π(Σ)` needs the translation of `spec/core.md` §5 item 14 into a `Program`, which is not part of
this library yet (`formal-lean-sealing` in `docs/design-review.md`).

* **Part 1** — `mt1_wfm_exists_unique`, `mt1_alternating_fixpoint_is_wfm` and
  `mt1_iteration_bound`: the well-founded model exists, is unique, and is the alternating fixpoint
  `wfs`, which reaches its fixpoint within `P.length` rounds of Γ², each computing Γ within
  `P.length` rounds of `step`, on lists of at most `P.length` atoms.
* **Part 2** — `mt1_unfounded_false` and its readings `mt1_cycle_false`, `mt1_underivable_false`
  and `mt1_unsupported_false`: atoms of an unfounded set are false, so atoms that support each
  other only through cycles, with no derivation from facts, are false.
* **Part 3** — `mt1_negated_atoms_false`: if every atom that occurs under `not` is false in the
  model, the model is two-valued and equals the least model of the program with every negative
  literal deleted. `mt1_negated_atoms_unsupported` derives the premise from the shape of `Π(Σ)`'s
  `obs` rules: every rule for a negated atom has a positive body atom that is false.
-/

namespace ULFormal

variable {α : Type} [DecidableEq α]

/-! ## Part 1: existence, uniqueness, and computation by the alternating fixpoint -/

/-- **MT-1 (1), existence and uniqueness.** Every finite ground normal program has exactly one
well-founded model. -/
theorem mt1_wfm_exists_unique (P : Program α) :
    (∃ M, IsWFM P M) ∧ ∀ M M', IsWFM P M → IsWFM P M' → M = M' :=
  ⟨⟨_, wfsInterp_isWFM P⟩, fun _ _ h h' => h.unique h'⟩

/-- **MT-1 (1), computation.** The alternating fixpoint `wfs P` is the well-founded model, and so
equals every well-founded model. -/
theorem mt1_alternating_fixpoint_is_wfm (P : Program α) :
    IsWFM P (wfsInterp P) ∧ ∀ M, IsWFM P M → M = wfsInterp P :=
  ⟨wfsInterp_isWFM P, fun _ h => h.eq_wfsInterp⟩

theorem length_chain_step_le (P : Program α) (N : List α) :
    ∀ i, (chain (step P N) [] i).length ≤ P.length
  | 0 => Nat.zero_le _
  | _ + 1 => List.length_filterMap_le _ _

/-- **MT-1 (1), iteration bound.** Γ reaches the least model of the reduct within `P.length`
applications of `step`, and the alternating fixpoint reaches the least fixpoint of Γ² within
`P.length` applications of Γ²; each Γ holds at most `P.length` atoms. `wfs P` therefore evaluates
`step` at most `(2 · P.length + 1) · P.length` times, each evaluation reading every rule of `P` once
against lists of at most `P.length` atoms: time polynomial in the size of `P`. -/
theorem mt1_iteration_bound (P : Program α) :
    (∀ N : List α, (∃ i, i ≤ P.length ∧ gamma P N = chain (step P N) [] i) ∧
        step P N (gamma P N) ⊆ gamma P N ∧ (gamma P N).length ≤ P.length) ∧
      (∃ i, i ≤ P.length ∧ afpTrue P = chain (gamma2 P) [] i) ∧
        gamma2 P (afpTrue P) ⊆ afpTrue P := by
  rw [← length_heads P]
  refine ⟨fun N => ⟨(gamma_spec P N).1, (gamma_spec P N).2, ?_⟩, (afpTrue_spec P).1,
    (afpTrue_spec P).2⟩
  obtain ⟨i, _, hi⟩ := (gamma_spec P N).1
  rw [hi, length_heads]
  exact length_chain_step_le P N i

/-! ## Part 2: anti-circularity -/

omit [DecidableEq α] in
/-- **MT-1 (2).** Every atom of an unfounded set with respect to the well-founded model is false in
it. -/
theorem mt1_unfounded_false {P : Program α} {M : Interp α} (hM : IsWFM P M) {A : α → Prop}
    (hA : Unfounded P M A) : ∀ a, A a → M.fls a :=
  fun a ha => (fls_iff_of_fix hM.1 a).mpr ⟨A, hA, ha⟩

omit [DecidableEq α] in
/-- `A` supports itself only through cycles: every rule for an atom of `A` has a positive body atom
in `A`. -/
def SelfSupported (P : Program α) (A : α → Prop) : Prop :=
  ∀ a, A a → ∀ r ∈ P, r.head = a → ∃ b ∈ r.pos, A b

omit [DecidableEq α] in
theorem SelfSupported.unfounded {P : Program α} {A : α → Prop} (h : SelfSupported P A)
    (I : Interp α) : Unfounded P I A := by
  intro a ha r hr hh
  obtain ⟨b, hb, hAb⟩ := h a ha r hr hh
  exact Or.inl ⟨b, hb, Or.inr hAb⟩

omit [DecidableEq α] in
/-- **MT-1 (2), mutual-support cycles.** Atoms that support each other only through cycles are
false in the well-founded model. -/
theorem mt1_cycle_false {P : Program α} {M : Interp α} (hM : IsWFM P M) {A : α → Prop}
    (hA : SelfSupported P A) : ∀ a, A a → M.fls a :=
  mt1_unfounded_false hM (hA.unfounded M)

/-- **MT-1 (2), anti-circularity.** An atom with no finite derivation from the facts of `P`, even
when every `not` literal is read as satisfied (`Derivable P []`, the reduct by `[]`), is false in
the well-founded model. -/
theorem mt1_underivable_false {P : Program α} {M : Interp α} (hM : IsWFM P M) {a : α}
    (h : ¬ Derivable P [] a) : M.fls a :=
  mt1_unfounded_false hM (unfounded_compl_gamma P M [] fun _ h => nomatch h) a
    fun ha => h (mem_gamma.mp ha)

omit [DecidableEq α] in
/-- **MT-1 (2), unsupported atoms.** An atom each of whose rules has a body literal false in the
well-founded model is false in it. -/
theorem mt1_unsupported_false {P : Program α} {M : Interp α} (hM : IsWFM P M) {a : α}
    (h : ∀ r ∈ P, r.head = a → (∃ b ∈ r.pos, M.fls b) ∨ (∃ b ∈ r.neg, M.tru b)) : M.fls a := by
  refine mt1_unfounded_false hM (A := fun x => x = a) ?_ a rfl
  intro x hx r hr hh
  rw [hx] at hh
  rcases h r hr hh with ⟨b, hb, hf⟩ | hn
  · exact Or.inl ⟨b, hb, Or.inl hf⟩
  · exact Or.inr hn

/-! ## Part 3: programs whose negated atoms are false -/

omit [DecidableEq α] in
/-- The program obtained from `P` by deleting every negative literal. -/
def Program.positive (P : Program α) : Program α := P.map fun r => { r with neg := [] }

omit [DecidableEq α] in
/-- `S` is a model of `P` read as a definite program: it is closed under every rule, the negative
body ignored. -/
def IsDefiniteModel (P : Program α) (S : α → Prop) : Prop :=
  ∀ r ∈ P, (∀ b ∈ r.pos, S b) → S r.head

/-- The least model of `P.positive`, computed. -/
def leastModel (P : Program α) : List α := gamma P.positive []

omit [DecidableEq α] in
theorem derivable_positive_iff {P : Program α} {a : α} :
    Derivable P.positive [] a ↔ Derivable P [] a := by
  constructor
  · intro h
    induction h with
    | rule r' hr' _ _ ih =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      exact .rule r hr (fun _ _ h => nomatch h) ih
  · intro h
    induction h with
    | rule r hr _ _ ih =>
      exact .rule { r with neg := [] } (List.mem_map.mpr ⟨r, hr, rfl⟩) (fun _ h => nomatch h) ih

theorem mem_leastModel {P : Program α} {a : α} : a ∈ leastModel P ↔ Derivable P [] a :=
  mem_gamma.trans derivable_positive_iff

/-- `leastModel P` is a model of `P.positive`. -/
theorem leastModel_isModel (P : Program α) : IsDefiniteModel P.positive (· ∈ leastModel P) :=
  fun _ hr hpos => gamma_closed hr (fun _ _ h => nomatch h) hpos

/-- `leastModel P` lies within every model of `P.positive`: it is the least model. -/
theorem leastModel_least (P : Program α) {S : α → Prop} (hS : IsDefiniteModel P.positive S) :
    ∀ a ∈ leastModel P, S a :=
  fun _ ha => (mem_gamma.mp ha).least fun r hr _ hpos => hS r hr hpos

/-- **MT-1 (3), general form.** If every atom that occurs under `not` in `P` is false in the
well-founded model, the model is two-valued, and its true atoms are those of the least model of
the program obtained by deleting every negative literal. -/
theorem mt1_negated_atoms_false {P : Program α} {M : Interp α} (hM : IsWFM P M)
    (hneg : ∀ r ∈ P, ∀ b ∈ r.neg, M.fls b) :
    M.TwoValued ∧ (∀ a, M.tru a ↔ a ∈ leastModel P) ∧ (∀ a, M.fls a ↔ a ∉ leastModel P) := by
  rw [hM.eq_wfsInterp] at hneg ⊢
  have hU : ∀ r ∈ P, r.Allowed (wfs P).2 := hneg
  have hK : ∀ r ∈ P, r.Allowed (wfs P).1 :=
    fun r hr b hb hbK => hneg r hr b hb (wfs_fst_sub_snd P hbK)
  have hKiff : ∀ a, a ∈ (wfs P).1 ↔ a ∈ leastModel P := fun a => by
    rw [← gamma_wfs_snd P a, mem_gamma, mem_leastModel]
    exact ⟨fun h => h.anti (List.nil_subset _), fun h => h.of_allowed hU⟩
  have hUiff : ∀ a, a ∈ (wfs P).2 ↔ a ∈ leastModel P := fun a => by
    show a ∈ gamma P (wfs P).1 ↔ _
    rw [mem_gamma, mem_leastModel]
    exact ⟨fun h => h.anti (List.nil_subset _), fun h => h.of_allowed hK⟩
  refine ⟨?_, hKiff, fun a => ⟨fun h h' => h ((hUiff a).mpr h'), fun h h' => h ((hUiff a).mp h')⟩⟩
  intro a
  cases h : memB a (leastModel P) with
  | true => exact Or.inl ((hKiff a).mpr (memB_iff.mp h))
  | false => exact Or.inr fun hU' => memB_false.mp h ((hUiff a).mp hU')

/-- **MT-1 (3), from unsupported negated atoms.** If every rule for an atom that occurs under `not`
has a positive body atom that is false in the well-founded model, as every rule
`obs(B, A) ← coll(B', A)` of `Π(Σ)` has when no `coll` atom is true or undefined, then every negated
atom is false, and the conclusion of `mt1_negated_atoms_false` holds. -/
theorem mt1_negated_atoms_unsupported {P : Program α} {M : Interp α} (hM : IsWFM P M)
    (h : ∀ r ∈ P, ∀ b ∈ r.neg, ∀ r' ∈ P, r'.head = b → ∃ c ∈ r'.pos, M.fls c) :
    (∀ r ∈ P, ∀ b ∈ r.neg, M.fls b) ∧ M.TwoValued ∧ (∀ a, M.tru a ↔ a ∈ leastModel P) ∧
      (∀ a, M.fls a ↔ a ∉ leastModel P) := by
  have hneg : ∀ r ∈ P, ∀ b ∈ r.neg, M.fls b :=
    fun r hr b hb => mt1_unsupported_false hM fun r' hr' hh => Or.inl (h r hr b hb r' hr' hh)
  exact ⟨hneg, mt1_negated_atoms_false hM hneg⟩

end ULFormal
