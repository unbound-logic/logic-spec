import ULFormal.Pi.MT1

/-!
# MT-3 for `Π(Σ)`

`spec/metatheory.md` MT-3 read for the program `pi σ Q` of `spec/core.md` §5 item 14, for every
state `σ` and query list `Q`.

* **Part 1** — `pi_mt3_non_explosion`: a collision supplies no premise to any record. Every `rec` or
  `live` atom that is true or undefined in the well-founded model, a present or possible record or
  authority, has a derivation from the facts of `Π(Σ)` by `recordRules (pi σ Q)`, the rules of
  `Π(Σ)` for `rec` and `live` atoms with every `not obs(…)` literal deleted, in which no `coll` or
  `obs` atom occurs (`recordRules_atoms`). A collision can only make an `obs` atom true or undefined,
  and so withhold authority; it never derives a record. An item `Z` with no such derivation has no
  record on any boundary, whatever collides.
* **Part 2** — `pi_mt3_bot_not_live`: no boundary holds a `Live` positive witness of `⊥`.
  `live(B, +, ⊥)` is never true, whichever rule would produce it: a true `live` atom has a true `rec`
  twin (`piOn_record_of_live`), the structural `rec(B, -, ⊥)` is true, so `coll(B, ⊥)` and
  `obs(B, ⊥)` are true, and every rule for `live(B, +, ⊥)` has the literal `not obs(B, ⊥)`. The
  theorem holds for every state; it does not need base admissibility (`⊥ ∉ G⁺`), only that `⊑` is
  reflexive on `𝔅(Σ)` (reading-obstruction-includes-self), which `BoundaryAlgebra` does not state and the theorem takes as a
  hypothesis. `pi_live_no_opposite` is the general form: a true `live(B, p, A)` has no true opposite
  record `rec(B, p̄, A)`.

Each theorem is proved for every stratified program `piOn₂ σ U₀ U`, whatever the strata
(`piOn₂_live_no_opposite`, `piOn₂_mt3_bot_not_live`, `piOn₂_mt3_non_explosion`), and read for
`pi σ Q` as a corollary under its own name; `recordRules_atoms` holds of `recordRules P` for every
program `P` whose rules are rules of some `piOn σ U`. Reflection values are data of `σ`
(`State.reflections`, `reflInsts`), so the theorems cover them directly; the stratified form also
covers the earlier reading of a reflection value through
`piOn₂ (σ.addObs extra) (univ σ []) (univ σ Q)`, whose strata are those of `σ`, not of
`σ.addObs extra` (`audit-reflection-reduction-strata`).
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N]

/-! ## Truth in a fixpoint -/

/-- The head of a rule whose body is true in a well-founded model is true in it. -/
theorem _root_.ULFormal.IsWFM.tru_of_rule {α : Type} {P : Program α} {M : Interp α} (hM : IsWFM P M) {r : Rule α}
    (hr : r ∈ P) (hpos : ∀ y ∈ r.pos, M.tru y) (hneg : ∀ y ∈ r.neg, M.fls y) : M.tru r.head :=
  (tru_iff_of_fix hM.1 r.head).mpr ⟨r, hr, rfl, hpos, hneg⟩

/-- A true atom is the head of a rule whose body is true. -/
theorem _root_.ULFormal.IsWFM.rule_of_tru {α : Type} {P : Program α} {M : Interp α} (hM : IsWFM P M) {x : α}
    (h : M.tru x) : ∃ r ∈ P, r.head = x ∧ (∀ y ∈ r.pos, M.tru y) ∧ (∀ y ∈ r.neg, M.fls y) :=
  (tru_iff_of_fix hM.1 x).mp h

/-- The true atoms of a well-founded model are those derivable in the reduct by the atoms that are
not false. -/
theorem _root_.ULFormal.IsWFM.tru_iff_derivable {α : Type} [DecidableEq α] {P : Program α} {M : Interp α}
    (hM : IsWFM P M) {x : α} : M.tru x ↔ Derivable P (wfs P).2 x := by
  rw [hM.eq_wfsInterp]
  show x ∈ (wfs P).1 ↔ _
  rw [← gamma_wfs_snd P x, mem_gamma]

/-- An atom that is not false in a well-founded model has a derivation from the facts, with every
`not` literal read as satisfied. Decided by `gamma`, so no excluded middle is used. -/
theorem _root_.ULFormal.IsWFM.derivable_of_not_fls {α : Type} [DecidableEq α] {P : Program α} {M : Interp α}
    (hM : IsWFM P M) {x : α} (h : ¬ M.fls x) : Derivable P [] x := by
  cases hx : memB x (gamma P []) with
  | true => exact mem_gamma.mp (memB_iff.mp hx)
  | false =>
    exact absurd (mt1_underivable_false hM fun hd => memB_false.mp hx (mem_gamma.mpr hd)) h

/-! ## `live` atoms and their `rec` twins -/

/-- The `rec` rule of an instance with no requirement is a rule of `Π(Σ)` when its conclusion lies
in `𝔅(Σ) × U`. -/
theorem recRule_nil_mem {σ : State N} {U : List (Item N)} {i : Inst N} (hi : i ∈ instances σ U)
    (hb : i.b ∈ σ.alg.bounds) (ha : i.a ∈ U) (hr : i.reqs = []) : i.recRule [] ∈ piOn σ U := by
  have hc : ([] : List (Prem N)) ∈ choices (i.usable σ.alg.bounds U) := by
    unfold Inst.usable
    rw [hr]
    exact List.mem_singleton_self _
  exact mem_piOn.mpr (Or.inl ⟨i, hi, mem_instRules.mpr ⟨hb, ha, [], hc, Or.inl rfl⟩⟩)

/-- **`live` implies `rec`, for derivations**, in `piOn₂`: the `rec` twin of each `live` rule
(`piOn₂_live_twin`) has the same premises, each as `rec` or `live`. -/
theorem piOn₂_record_of_live {σ : State N} {U₀ U : List (Item N)} {K : List (PiAtom N)} :
    ∀ {x : PiAtom N}, Derivable (piOn₂ σ U₀ U) K x →
      ∀ {b : N} {p : Pol} {a : Item N}, x = .live b p a →
        Derivable (piOn₂ σ U₀ U) K (.record b p a) := by
  intro x h
  induction h with
  | rule r hr _ hpos ih =>
    intro b p a hx
    obtain ⟨ps, _, hps, _, hrec⟩ := piOn₂_live_twin hr hx
    refine Derivable.rule _ hrec (fun _ h => nomatch h) ?_
    intro y hy
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    have hmem : pr.liveAtom ∈ r.pos := by
      rw [hps]
      exact List.mem_map_of_mem hpr
    rcases pr with ⟨b', p', a', l⟩
    cases l with
    | false => exact ih _ hmem rfl
    | true => exact hpos _ hmem

/-- **`live` implies `rec`, for derivations.** A derivation of `live(B, p, A)` in a reduct of
`Π(Σ)` gives one of `rec(B, p, A)` in the same reduct: the `rec` twin of each `live` rule
(`piOn_live_twin`) has the same premises, each as `rec` or `live`. -/
theorem piOn_record_of_live {σ : State N} {U : List (Item N)} {K : List (PiAtom N)}
    {x : PiAtom N} (h : Derivable (piOn σ U) K x) {b : N} {p : Pol} {a : Item N}
    (hx : x = .live b p a) : Derivable (piOn σ U) K (.record b p a) := by
  rw [← piOn₂_self] at h ⊢
  exact piOn₂_record_of_live h hx

/-- **`live` implies `rec`, in the model.** A true `live(B, p, A)` has a true `rec(B, p, A)`. -/
theorem pi_record_of_live {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {b : N} {p : Pol} {a : Item N} (h : M.tru (.live b p a)) :
    M.tru (.record b p a) :=
  hM.tru_iff_derivable.mpr (piOn₂_record_of_live (hM.tru_iff_derivable.mp h) rfl)

/-- **A `Live` record has no opposite record**, in every stratified program. If `live(B, p, A)` is
true, `rec(B, p̄, A)` is not: both records would make `coll(B, A)` and, `⊑` being reflexive on
`𝔅(Σ)`, `obs(B, A)` true, while every rule for `live(B, p, A)` has the literal `not obs(B, A)`. -/
theorem piOn₂_live_no_opposite {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hrefl : ∀ b ∈ σ.alg.bounds, σ.alg.refines b b = true) (hM : IsWFM (piOn₂ σ U₀ U) M) {b : N}
    {p : Pol} {a : Item N} (h : M.tru (.live b p a)) : ¬ M.tru (.record b p.opp a) := by
  intro hopp
  obtain ⟨r, hr, hh, _, hneg⟩ := hM.rule_of_tru h
  have hobsF : M.fls (.obs b a) :=
    hneg _ (by rw [piOn_live (piOn₂_sub hr) hh]; exact List.mem_singleton_self _)
  obtain ⟨hb, ha⟩ := piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)
  rw [hh] at hb ha
  have hrec : M.tru (.record b p a) :=
    hM.tru_iff_derivable.mpr (piOn₂_record_of_live (hM.tru_iff_derivable.mp h) rfl)
  have hcoll : M.tru (.coll b a) := by
    refine hM.tru_of_rule (piOn₂_coll_mem hb ha) ?_ (fun _ h => nomatch h)
    intro y hy
    cases p with
    | pos =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hrec
      · rw [List.mem_singleton.mp hy]; exact hopp
    | neg =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hopp
      · rw [List.mem_singleton.mp hy]; exact hrec
  have hobs : M.tru (.obs b a) := by
    refine hM.tru_of_rule (piOn₂_obs_mem hb hb (hrefl b hb) ha) ?_ (fun _ h => nomatch h)
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact hcoll
  exact hM.consistent _ hobs hobsF

/-- **A `Live` record has no opposite record**, in `Π(Σ)`. -/
theorem pi_live_no_opposite {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hrefl : ∀ b ∈ σ.alg.bounds, σ.alg.refines b b = true) (hM : IsWFM (pi σ Q) M) {b : N}
    {p : Pol} {a : Item N} (h : M.tru (.live b p a)) : ¬ M.tru (.record b p.opp a) :=
  piOn₂_live_no_opposite hrefl hM h

/-! ## Part 2 -/

/-- **MT-3 (2), non-witnessing of `⊥`**, for every stratified program: `live(B, +, ⊥)` is never true
in the well-founded model, whichever rule would produce it. The one hypothesis is that `⊑` is
reflexive on `𝔅(Σ)` (reading-obstruction-includes-self). -/
theorem piOn₂_mt3_bot_not_live {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hrefl : ∀ b ∈ σ.alg.bounds, σ.alg.refines b b = true) (hM : IsWFM (piOn₂ σ U₀ U) M) (b : N) :
    ¬ M.tru (.live b .pos .bot) := by
  intro h
  obtain ⟨r, hr, hh, _, _⟩ := hM.rule_of_tru h
  obtain ⟨hb, ha⟩ := piOn_atoms (piOn₂_sub hr) r.head (List.mem_cons_self ..)
  rw [hh] at hb ha
  have hi : (⟨b, .neg, .bot, []⟩ : Inst N) ∈ instances σ U := by
    unfold instances
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ ?_)))))))
    exact List.mem_append_left _ (List.mem_map_of_mem hb)
  have hneg : M.tru (.record b .neg .bot) :=
    hM.tru_of_rule (piOn₂_mem (recRule_nil_mem hi hb ha rfl) fun _ _ h => nomatch h)
      (fun _ h => nomatch h) (fun _ h => nomatch h)
  exact piOn₂_live_no_opposite hrefl hM h hneg

/-- **MT-3 (2) for `Π(Σ)`, non-witnessing of `⊥`.** No boundary holds a `Live` positive witness of
`⊥`: `live(B, +, ⊥)` is never true in the well-founded model, whichever rule would produce it. Every
state is covered, base admissibility (`⊥ ∉ G⁺`) included or not; the one hypothesis is that `⊑` is
reflexive on `𝔅(Σ)` (reading-obstruction-includes-self). -/
theorem pi_mt3_bot_not_live {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hrefl : ∀ b ∈ σ.alg.bounds, σ.alg.refines b b = true) (hM : IsWFM (pi σ Q) M) (b : N) :
    ¬ M.tru (.live b .pos .bot) :=
  piOn₂_mt3_bot_not_live hrefl hM b

/-! ## Part 1 -/

/-- Whether an atom is a `rec` or a `live` atom. -/
def PiAtom.isRecLive : PiAtom N → Bool
  | .record .. => true
  | .live .. => true
  | _ => false

/-- The rules of a program of `Π(Σ)` for `rec` and `live` atoms, with every `not obs(…)` literal
deleted: the rules of item 14's table read with no obstruction. -/
def recordRules (P : Program (PiAtom N)) : Program (PiAtom N) :=
  (P.filter fun r => r.head.isRecLive).map fun r => { r with neg := [] }

omit [DecidableEq N] [Ord N] in
theorem Prem.recAtom_isRecLive (pr : Prem N) : pr.recAtom.isRecLive = true := by
  rcases Prem.recAtom_cases pr with h | h <;> rw [h] <;> rfl

/-- The positive body of a rule of `Π(Σ)` for a `rec` or `live` atom has only `rec` and `live`
atoms. -/
theorem piOn_pos_isRecLive {σ : State N} {U : List (Item N)} {r : Rule (PiAtom N)}
    (hr : r ∈ piOn σ U) (hh : r.head.isRecLive = true) : ∀ y ∈ r.pos, y.isRecLive = true := by
  intro y hy
  rcases piOn_cases hr with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ |
      ⟨b, _, a, _, b', _, _, rfl⟩
  · obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hy
    exact Prem.recAtom_isRecLive pr
  · obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hy
    rfl
  · cases hh
  · cases hh

/-- **No collision atom in a derivation of a record.** For a program `P` whose rules are rules of
`piOn σ U`, as those of `piOn₂ σ U₀ U` and of `pi σ Q` are (`piOn₂_sub`, `pi_sub`), every atom of
every rule of `recordRules P`, head and bodies, is a `rec` or a `live` atom: no `coll` or `obs` atom
occurs. -/
theorem recordRules_atoms {σ : State N} {U : List (Item N)} {P : Program (PiAtom N)}
    (hP : ∀ r ∈ P, r ∈ piOn σ U) {r : Rule (PiAtom N)} (hr : r ∈ recordRules P) :
    ∀ x ∈ r.head :: (r.pos ++ r.neg), x.isRecLive = true := by
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hr0, hh⟩ := List.mem_filter.mp hr0
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hh
  · rcases List.mem_append.mp hx with hx | hx
    · exact piOn_pos_isRecLive (hP _ hr0) hh x hx
    · exact absurd hx List.not_mem_nil

omit [DecidableEq N] [Ord N] in
/-- A derivation of a `rec` or `live` atom from the facts of a program whose rules for `rec` and
`live` atoms have only `rec` and `live` premises is a derivation by `recordRules`. -/
theorem derivable_recordRules {P : Program (PiAtom N)}
    (hP : ∀ r ∈ P, r.head.isRecLive = true → ∀ y ∈ r.pos, y.isRecLive = true) :
    ∀ {x : PiAtom N}, Derivable P [] x → x.isRecLive = true → Derivable (recordRules P) [] x := by
  intro x h
  induction h with
  | rule r hr _ _ ih =>
    intro hh
    have hmem : { r with neg := [] } ∈ recordRules P :=
      List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hh⟩, rfl⟩
    exact Derivable.rule { r with neg := [] } hmem (fun _ h => absurd h List.not_mem_nil)
      fun y hy => ih y hy (hP r hr hh y hy)

/-- A derivation of a `rec` or `live` atom from the facts of `Π(Σ)` is a derivation by
`recordRules`. -/
theorem piOn_derivable_recordRules {σ : State N} {U : List (Item N)} {x : PiAtom N}
    (h : Derivable (piOn σ U) [] x) (hx : x.isRecLive = true) :
    Derivable (recordRules (piOn σ U)) [] x :=
  derivable_recordRules (fun _ hr => piOn_pos_isRecLive hr) h hx

/-- **MT-3 (1), non-explosion**, for every stratified program `P = piOn₂ σ U₀ U`: every `rec` or
`live` atom that is true or undefined in the well-founded model has a derivation from the facts of
`P` by `recordRules P`, in which no `coll` or `obs` atom occurs (`recordRules_atoms`). -/
theorem piOn₂_mt3_non_explosion {σ : State N} {U₀ U : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (piOn₂ σ U₀ U) M) {x : PiAtom N} (hx : x.isRecLive = true) (h : ¬ M.fls x) :
    Derivable (recordRules (piOn₂ σ U₀ U)) [] x :=
  derivable_recordRules (fun _ hr => piOn_pos_isRecLive (piOn₂_sub hr)) (hM.derivable_of_not_fls h)
    hx

/-- **MT-3 (1) for `Π(Σ)`, non-explosion.** A collision supplies no premise to any record: every
`rec` or `live` atom that is true or undefined in the well-founded model has a derivation from the
facts of `Π(Σ)` by `recordRules (pi σ Q)`, in which no `coll` or `obs` atom occurs
(`recordRules_atoms`). An item with no such derivation has no record, whatever collides. -/
theorem pi_mt3_non_explosion {σ : State N} {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) {x : PiAtom N} (hx : x.isRecLive = true) (h : ¬ M.fls x) :
    Derivable (recordRules (pi σ Q)) [] x :=
  piOn₂_mt3_non_explosion hM hx h

end ULFormal.Pi
