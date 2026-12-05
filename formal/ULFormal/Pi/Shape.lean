import ULFormal.Pi.Program

/-!
# The shape of `Π(Σ)`

The facts about the rules of `Π(Σ)` that the metatheory reads off item 14's program, proved for
`piOn σ U` with any list `U` of items. `pi σ Q` is `piOn₂ σ (univ σ []) (univ σ Q)`, whose rules are
rules of `piOn σ (univ σ Q)` (`piOn₂_sub`, `pi_sub`), so each applies to it and to every stratified
program `piOn₂ σ U₀ U`. None depends on which instances the table of item 14 yields, only on how
`instRules`, `collRules` and `obsRules` turn instances into rules:

* negation occurs only through `obs`, in the `live` rule of an instance, as `not obs(B, A)` for the
  instance's own conclusion `(B, p, A)` (`piOn_neg`, `piOn_live`, `piOn_record`);
* `coll(B, A)` has the one rule `coll(B, A) ← rec(B, +, A), rec(B, -, A)` (`piOn_coll`,
  `piOn_coll_mem`), and `obs(B, A)` the rules `obs(B, A) ← coll(B', A)` for the `B' ∈ 𝔅(Σ)` with
  `B' ⊑ B` (`piOn_obs`, `piOn_obs_mem`);
* `obs` is never a positive premise, and `coll` is one only in the `obs` rules (`piOn_obs_not_pos`,
  `piOn_coll_pos`);
* every atom of every rule lies in `𝔅(Σ) × U` (`piOn_atoms`);
* the `live` rule of an instance has only `live` premises, and comes with the instance's `rec` rule,
  whose premises are the same records, each as `rec` or `live` (`piOn_live_twin`).
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-- The boundary of an atom of `Π(Σ)`. -/
def PiAtom.bnd : PiAtom N → N
  | .record b _ _ => b
  | .live b _ _ => b
  | .coll b _ => b
  | .obs b _ => b

/-- The item of an atom of `Π(Σ)`. -/
def PiAtom.item : PiAtom N → Item N
  | .record _ _ a => a
  | .live _ _ a => a
  | .coll _ a => a
  | .obs _ a => a

theorem Prem.recAtom_bnd (pr : Prem N) : pr.recAtom.bnd = pr.b := by
  cases pr with
  | mk b p a l => cases l <;> rfl

theorem Prem.recAtom_item (pr : Prem N) : pr.recAtom.item = pr.a := by
  cases pr with
  | mk b p a l => cases l <;> rfl

theorem Prem.recAtom_cases (pr : Prem N) :
    pr.recAtom = .record pr.b pr.p pr.a ∨ pr.recAtom = .live pr.b pr.p pr.a := by
  cases pr with
  | mk b p a l => cases l with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl

/-- Every premise of a choice comes from an alternative of a requirement. -/
theorem mem_choices {α : Type} :
    ∀ {L : List (List (List α))} {ps : List α}, ps ∈ choices L →
      ∀ x ∈ ps, ∃ alts ∈ L, ∃ alt ∈ alts, x ∈ alt
  | [], ps, h, x, hx => by
      have hps : ps = [] := List.mem_singleton.mp h
      subst hps
      exact absurd hx List.not_mem_nil
  | alts :: rest, _, h, x, hx => by
      obtain ⟨alt, halt, hps⟩ := List.mem_flatMap.mp h
      obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hps
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨alts, List.mem_cons.mpr (Or.inl rfl), alt, halt, hx⟩
      · obtain ⟨alts', h1, alt', h2, h3⟩ := mem_choices hqs x hx
        exact ⟨alts', List.mem_cons.mpr (Or.inr h1), alt', h2, h3⟩

theorem mem_collRules {Bs : List N} {U : List (Item N)} {r : Rule (PiAtom N)} :
    r ∈ collRules Bs U ↔
      ∃ b ∈ Bs, ∃ a ∈ U, r = ⟨.coll b a, [.record b .pos a, .record b .neg a], []⟩ := by
  unfold collRules
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨b, hb, a, ha, rfl⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨b, hb, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

theorem mem_obsRules {A : BoundaryAlgebra N} {U : List (Item N)} {r : Rule (PiAtom N)} :
    r ∈ obsRules A U ↔
      ∃ b ∈ A.bounds, ∃ a ∈ U, ∃ b' ∈ A.bounds, A.refines b' b = true ∧
        r = ⟨.obs b a, [.coll b' a], []⟩ := by
  unfold obsRules BoundaryAlgebra.subs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp h
    obtain ⟨hb'B, hr⟩ := List.mem_filter.mp hb'
    exact ⟨b, hb, a, ha, b', hb'B, hr, rfl⟩
  · rintro ⟨b, hb, a, ha, b', hb', hr, rfl⟩
    exact ⟨b, hb, List.mem_flatMap.mpr
      ⟨a, ha, List.mem_map.mpr ⟨b', List.mem_filter.mpr ⟨hb', hr⟩, rfl⟩⟩⟩

section Rules

variable [DecidableEq N]

/-- The premises of a choice among the usable alternatives lie in `𝔅(Σ) × U`. -/
theorem inRange_of_mem_choices {Bs : List N} {U : List (Item N)} {i : Inst N} {ps : List (Prem N)}
    (h : ps ∈ choices (i.usable Bs U)) : ∀ pr ∈ ps, pr.b ∈ Bs ∧ pr.a ∈ U := by
  intro pr hpr
  obtain ⟨alts, halts, alt, halt, hx⟩ := mem_choices h pr hpr
  obtain ⟨alts0, _, rfl⟩ := List.mem_map.mp halts
  have hin := List.all_eq_true.mp (List.mem_filter.mp halt).2 pr hx
  rw [Prem.inRange, Bool.and_eq_true] at hin
  exact ⟨memB_iff.mp hin.1, memB_iff.mp hin.2⟩

theorem mem_instRules {Bs : List N} {U : List (Item N)} {i : Inst N} {r : Rule (PiAtom N)} :
    r ∈ instRules Bs U i ↔
      i.b ∈ Bs ∧ i.a ∈ U ∧ ∃ ps ∈ choices (i.usable Bs U), r = i.recRule ps ∨ r = i.liveRule ps := by
  unfold instRules
  cases hb : memB i.b Bs <;> cases ha : memB i.a U
  case true.true =>
    show r ∈ (choices (i.usable Bs U)).flatMap (fun ps => [i.recRule ps, i.liveRule ps]) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨ps, hps, hr⟩
      refine ⟨memB_iff.mp hb, memB_iff.mp ha, ps, hps, ?_⟩
      rcases List.mem_cons.mp hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr (List.mem_singleton.mp hr)
    · rintro ⟨_, _, ps, hps, hr⟩
      refine ⟨ps, hps, ?_⟩
      rcases hr with rfl | rfl
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl))
  all_goals
    show r ∈ ([] : Program (PiAtom N)) ↔ _
    constructor
    · intro h
      exact absurd h List.not_mem_nil
    · rintro ⟨h1, h2, _⟩
      first
        | exact absurd h1 (memB_false.mp hb)
        | exact absurd h2 (memB_false.mp ha)

end Rules

section Shape

variable [DecidableEq N] [Ord N] {σ : State N} {U : List (Item N)} {r : Rule (PiAtom N)}

theorem pi_eq (σ : State N) (Q : List (Item N)) : pi σ Q = piOn₂ σ (univ σ []) (univ σ Q) := rfl

theorem mem_piOn :
    r ∈ piOn σ U ↔ (∃ i ∈ instances σ U, r ∈ instRules σ.alg.bounds U i) ∨
      r ∈ collRules σ.alg.bounds U ∨ r ∈ obsRules σ.alg U := by
  unfold piOn
  rw [List.mem_append, List.mem_append, List.mem_flatMap, or_assoc]

/-- **Classification.** A rule of `Π(Σ)` is the `rec` or the `live` rule of an instance whose
conclusion and premises lie in `𝔅(Σ) × U`, a `coll` rule, or an `obs` rule. -/
theorem piOn_cases (h : r ∈ piOn σ U) :
    (∃ i : Inst N, ∃ ps ∈ choices (i.usable σ.alg.bounds U), i.b ∈ σ.alg.bounds ∧ i.a ∈ U ∧
        (r = i.recRule ps ∨ r = i.liveRule ps)) ∨
      (∃ b ∈ σ.alg.bounds, ∃ a ∈ U, r = ⟨.coll b a, [.record b .pos a, .record b .neg a], []⟩) ∨
      (∃ b ∈ σ.alg.bounds, ∃ a ∈ U, ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' b = true ∧
        r = ⟨.obs b a, [.coll b' a], []⟩) := by
  rcases mem_piOn.mp h with ⟨i, _, hr⟩ | hr | hr
  · obtain ⟨hb, ha, ps, hps, hr⟩ := mem_instRules.mp hr
    exact Or.inl ⟨i, ps, hps, hb, ha, hr⟩
  · exact Or.inr (Or.inl (mem_collRules.mp hr))
  · exact Or.inr (Or.inr (mem_obsRules.mp hr))

/-- **(S1) Negation only through `obs`.** A rule with a negative body is the `live` rule of an
instance with conclusion `(B, p, A)`, and its negative body is `obs(B, A)` alone. -/
theorem piOn_neg (h : r ∈ piOn σ U) :
    r.neg = [] ∨ ∃ b p a, r.head = .live b p a ∧ r.neg = [.obs b a] := by
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ | ⟨b, _, a, _, b', _, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i.b, i.p, i.a, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- A rule for `live(B, p, A)` has the negative body `not obs(B, A)`. -/
theorem piOn_live {b : N} {p : Pol} {a : Item N} (h : r ∈ piOn σ U) (hh : r.head = .live b p a) :
    r.neg = [.obs b a] := by
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ | ⟨b, _, a, _, b', _, _, rfl⟩
  · cases hh
  · cases hh
    rfl
  · cases hh
  · cases hh

/-- A rule for `rec(B, p, A)` has no negative body. -/
theorem piOn_record {b : N} {p : Pol} {a : Item N} (h : r ∈ piOn σ U)
    (hh : r.head = .record b p a) : r.neg = [] := by
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ | ⟨b, _, a, _, b', _, _, rfl⟩
  · rfl
  · cases hh
  · cases hh
  · cases hh

/-- **(S3)** The rules for `coll(B, A)` are `coll(B, A) ← rec(B, +, A), rec(B, -, A)`. -/
theorem piOn_coll {b : N} {a : Item N} (h : r ∈ piOn σ U) (hh : r.head = .coll b a) :
    r.pos = [.record b .pos a, .record b .neg a] ∧ r.neg = [] := by
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ | ⟨b, _, a, _, b', _, _, rfl⟩
  · cases hh
  · cases hh
  · cases hh
    exact ⟨rfl, rfl⟩
  · cases hh

theorem piOn_coll_mem {b : N} {a : Item N} (hb : b ∈ σ.alg.bounds) (ha : a ∈ U) :
    (⟨.coll b a, [.record b .pos a, .record b .neg a], []⟩ : Rule (PiAtom N)) ∈ piOn σ U :=
  mem_piOn.mpr (Or.inr (Or.inl (mem_collRules.mpr ⟨b, hb, a, ha, rfl⟩)))

/-- **(S2)** The rules for `obs(B, A)` are `obs(B, A) ← coll(B', A)` for boundaries `B' ⊑ B` of
`𝔅(Σ)`. -/
theorem piOn_obs {b : N} {a : Item N} (h : r ∈ piOn σ U) (hh : r.head = .obs b a) :
    ∃ b' ∈ σ.alg.bounds, σ.alg.refines b' b = true ∧ r.pos = [.coll b' a] ∧ r.neg = [] := by
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ | ⟨b, _, a, _, b', hb', hr, rfl⟩
  · cases hh
  · cases hh
  · cases hh
  · cases hh
    exact ⟨b', hb', hr, rfl, rfl⟩

theorem piOn_obs_mem {b b' : N} {a : Item N} (hb : b ∈ σ.alg.bounds) (hb' : b' ∈ σ.alg.bounds)
    (hr : σ.alg.refines b' b = true) (ha : a ∈ U) :
    (⟨.obs b a, [.coll b' a], []⟩ : Rule (PiAtom N)) ∈ piOn σ U :=
  mem_piOn.mpr (Or.inr (Or.inr (mem_obsRules.mpr ⟨b, hb, a, ha, b', hb', hr, rfl⟩)))

/-- **(S4)** `obs` is never a positive premise. -/
theorem piOn_obs_not_pos {b : N} {a : Item N} (h : r ∈ piOn σ U) : PiAtom.obs b a ∉ r.pos := by
  intro hx
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b, _, a, _, rfl⟩ | ⟨b, _, a, _, b', _, _, rfl⟩
  · obtain ⟨pr, _, he⟩ := List.mem_map.mp hx
    rcases Prem.recAtom_cases pr with h' | h' <;> rw [h'] at he <;> cases he
  · obtain ⟨pr, _, he⟩ := List.mem_map.mp hx
    cases he
  · rcases List.mem_cons.mp hx with he | hx
    · cases he
    · cases List.mem_singleton.mp hx
  · cases List.mem_singleton.mp hx

/-- **(S4)** `coll(B, A)` is a positive premise only of the rules `obs(B'', A) ← coll(B, A)` with
`B ⊑ B''`. -/
theorem piOn_coll_pos {b : N} {a : Item N} (h : r ∈ piOn σ U) (hx : PiAtom.coll b a ∈ r.pos) :
    ∃ b'', r.head = .obs b'' a ∧ σ.alg.refines b b'' = true := by
  rcases piOn_cases h with ⟨i, ps, _, _, _, rfl | rfl⟩ | ⟨b₀, _, a₀, _, rfl⟩ | ⟨b₀, _, a₀, _, b', _, hr, rfl⟩
  · obtain ⟨pr, _, he⟩ := List.mem_map.mp hx
    rcases Prem.recAtom_cases pr with h' | h' <;> rw [h'] at he <;> cases he
  · obtain ⟨pr, _, he⟩ := List.mem_map.mp hx
    cases he
  · rcases List.mem_cons.mp hx with he | hx
    · cases he
    · cases List.mem_singleton.mp hx
  · cases List.mem_singleton.mp hx
    exact ⟨b₀, rfl, hr⟩

/-- **Range.** Every atom of a rule of `piOn σ U`, head and bodies, lies in `𝔅(Σ) × U`. -/
theorem piOn_atoms (h : r ∈ piOn σ U) :
    ∀ x ∈ r.head :: (r.pos ++ r.neg), x.bnd ∈ σ.alg.bounds ∧ x.item ∈ U := by
  intro x hx
  rcases piOn_cases h with ⟨i, ps, hps, hb, ha, rfl | rfl⟩ | ⟨b, hb, a, ha, rfl⟩ |
      ⟨b, hb, a, ha, b', hb', _, rfl⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb, ha⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
        rw [Prem.recAtom_bnd, Prem.recAtom_item]
        exact inRange_of_mem_choices hps pr hpr
      · exact absurd hx List.not_mem_nil
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb, ha⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
        exact inRange_of_mem_choices hps pr hpr
      · cases List.mem_singleton.mp hx
        exact ⟨hb, ha⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb, ha⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hb, ha⟩
        · cases List.mem_singleton.mp hx
          exact ⟨hb, ha⟩
      · exact absurd hx List.not_mem_nil
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb, ha⟩
    · rcases List.mem_append.mp hx with hx | hx
      · cases List.mem_singleton.mp hx
        exact ⟨hb', ha⟩
      · exact absurd hx List.not_mem_nil

/-- **`live` and `rec`.** A rule for `live(B, p, A)` is `live(B, p, A) ← live(P₁), …, live(Pₙ),
not obs(B, A)` for premises `Pᵢ` of `𝔅(Σ) × U`, and `Π(Σ)` also holds the rule for `rec(B, p, A)`
with the same premises, each as `rec(Pᵢ)` (a record premise) or `live(Pᵢ)` (a `Live` premise). -/
theorem piOn_live_twin {b : N} {p : Pol} {a : Item N} (h : r ∈ piOn σ U)
    (hh : r.head = .live b p a) :
    ∃ ps : List (Prem N), (∀ pr ∈ ps, pr.b ∈ σ.alg.bounds ∧ pr.a ∈ U) ∧
      r.pos = ps.map Prem.liveAtom ∧ r.neg = [.obs b a] ∧
      (⟨.record b p a, ps.map Prem.recAtom, []⟩ : Rule (PiAtom N)) ∈ piOn σ U := by
  rcases mem_piOn.mp h with ⟨i, hi, hr⟩ | hr | hr
  · obtain ⟨hb, ha, ps, hps, hr⟩ := mem_instRules.mp hr
    rcases hr with rfl | rfl
    · cases hh
    · cases hh
      refine ⟨ps, inRange_of_mem_choices hps, rfl, rfl, ?_⟩
      exact mem_piOn.mpr (Or.inl ⟨i, hi, mem_instRules.mpr ⟨hb, ha, ps, hps, Or.inl rfl⟩⟩)
  · obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr
    cases hh
  · obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr
    cases hh

end Shape

/-! ## Queries evaluated above `Σ`

`pi σ Q` is `piOn₂ σ (univ σ []) (univ σ Q)`: the rules of `piOn σ (univ σ Q)` less those whose head
lies over `U(Σ, ∅)` and one of whose premises does not (item 14, Atoms). `mem_piOn₂_iff` states this,
and every fact of `piOn` that speaks of the rules a program holds, not of the rules it lacks, carries
over through `piOn₂_sub`. -/

/-- Filtering the alternatives more strictly leaves fewer choices. -/
theorem choices_filter_mono {α : Type} {p q : List α → Bool}
    (hpq : ∀ alt, p alt = true → q alt = true) :
    ∀ (L : List (List (List α))) {ps : List α}, ps ∈ choices (L.map fun alts => alts.filter p) →
      ps ∈ choices (L.map fun alts => alts.filter q)
  | [], _, h => h
  | alts :: rest, _, h => by
    simp only [List.map_cons] at h ⊢
    obtain ⟨alt, halt, hps⟩ := List.mem_flatMap.mp h
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hps
    obtain ⟨halt, hp⟩ := List.mem_filter.mp halt
    exact List.mem_flatMap.mpr ⟨alt, List.mem_filter.mpr ⟨halt, hpq alt hp⟩,
      List.mem_map.mpr ⟨qs, choices_filter_mono hpq rest hqs, rfl⟩⟩

/-- A choice whose elements all satisfy `g` is a choice among the alternatives that satisfy `g`. -/
theorem choices_filter_all {α : Type} {p : List α → Bool} {g : α → Bool} :
    ∀ (L : List (List (List α))) {ps : List α}, ps ∈ choices (L.map fun alts => alts.filter p) →
      (∀ x ∈ ps, g x = true) →
      ps ∈ choices (L.map fun alts => alts.filter fun alt => p alt && alt.all g)
  | [], _, h, _ => h
  | alts :: rest, _, h, hg => by
    simp only [List.map_cons] at h ⊢
    obtain ⟨alt, halt, hps⟩ := List.mem_flatMap.mp h
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hps
    obtain ⟨halt, hp⟩ := List.mem_filter.mp halt
    refine List.mem_flatMap.mpr ⟨alt, List.mem_filter.mpr ⟨halt, ?_⟩, List.mem_map.mpr
      ⟨qs, choices_filter_all rest hqs fun x hx => hg x (List.mem_append_right _ hx), rfl⟩⟩
    rw [hp, Bool.true_and, List.all_eq_true]
    exact fun x hx => hg x (List.mem_append_left _ hx)

section Strata

variable [DecidableEq N]

/-- The rules of `instRules₂` are rules of `instRules`. -/
theorem instRules₂_sub {Bs : List N} {U₀ U : List (Item N)} {i : Inst N} {r : Rule (PiAtom N)}
    (h : r ∈ instRules₂ Bs U₀ U i) : r ∈ instRules Bs U i := by
  unfold instRules₂ at h
  cases ha : memB i.a U₀ <;> simp only [ha, Bool.cond_true, Bool.cond_false] at h
  · exact h
  · obtain ⟨hb, haU, ps, hps, hr⟩ := mem_instRules.mp h
    refine mem_instRules.mpr ⟨hb, (List.mem_filter.mp haU).1, ps, ?_, hr⟩
    unfold Inst.usable at hps ⊢
    refine choices_filter_mono (fun alt halt => ?_) _ hps
    rw [List.all_eq_true] at halt ⊢
    intro pr hpr
    have h := halt pr hpr
    unfold Prem.inRange at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, memB_iff.mpr (List.mem_filter.mp (memB_iff.mp h.2)).1⟩

/-- A rule of `instRules` whose premises lie over `U₀` when its conclusion does is a rule of
`instRules₂`. -/
theorem instRules₂_mem {Bs : List N} {U₀ U : List (Item N)} {i : Inst N} {r : Rule (PiAtom N)}
    (h : r ∈ instRules Bs U i) (hlow : i.a ∈ U₀ → ∀ y ∈ r.pos, y.item ∈ U₀) :
    r ∈ instRules₂ Bs U₀ U i := by
  unfold instRules₂
  cases ha : memB i.a U₀ <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact h
  · obtain ⟨hb, haU, ps, hps, hr⟩ := mem_instRules.mp h
    have hps₀ : ∀ pr ∈ ps, (fun pr : Prem N => memB pr.a U₀) pr = true := by
      intro pr hpr
      apply memB_iff.mpr
      have hl := hlow (memB_iff.mp ha)
      rcases hr with rfl | rfl
      · have h' := hl pr.recAtom (List.mem_map_of_mem hpr)
        rwa [Prem.recAtom_item] at h'
      · exact hl pr.liveAtom (List.mem_map_of_mem hpr)
    refine mem_instRules.mpr ⟨hb, List.mem_filter.mpr ⟨haU, ha⟩, ps, ?_, hr⟩
    unfold Inst.usable at hps ⊢
    refine choices_filter_mono (fun alt halt => ?_) _ (choices_filter_all _ hps hps₀)
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at halt
    rw [List.all_eq_true]
    intro pr hpr
    have h1 := halt.1 pr hpr
    unfold Prem.inRange at h1 ⊢
    rw [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, memB_iff.mpr (List.mem_filter.mpr ⟨memB_iff.mp h1.2, halt.2 pr hpr⟩)⟩

/-- With equal strata, `instRules₂` is `instRules`. -/
theorem instRules₂_self (Bs : List N) (U : List (Item N)) : instRules₂ Bs U U = instRules Bs U := by
  funext i
  unfold instRules₂
  have hf : (U.filter fun a => memB a U) = U :=
    List.filter_eq_self.mpr fun a ha => memB_iff.mpr ha
  rw [hf, Bool.cond_self]

variable [Ord N] {σ : State N} {U₀ U : List (Item N)} {r : Rule (PiAtom N)}

/-- With equal strata, `piOn₂` is `piOn`: in particular `pi σ []` is `piOn σ (univ σ [])`. -/
theorem piOn₂_self (σ : State N) (U : List (Item N)) : piOn₂ σ U U = piOn σ U := by
  unfold piOn₂ piOn
  rw [instRules₂_self]

theorem pi_nil (σ : State N) : pi σ [] = piOn σ (univ σ []) := piOn₂_self σ _

theorem mem_piOn₂ :
    r ∈ piOn₂ σ U₀ U ↔ (∃ i ∈ instances σ U, r ∈ instRules₂ σ.alg.bounds U₀ U i) ∨
      r ∈ collRules σ.alg.bounds U ∨ r ∈ obsRules σ.alg U := by
  unfold piOn₂
  rw [List.mem_append, List.mem_append, List.mem_flatMap, or_assoc]

/-- **Stratified queries.** The rules of `piOn₂ σ U₀ U` are the rules of `piOn σ U` whose positive
premises lie over `U₀` when their head does. -/
theorem mem_piOn₂_iff :
    r ∈ piOn₂ σ U₀ U ↔ r ∈ piOn σ U ∧ (r.head.item ∈ U₀ → ∀ y ∈ r.pos, y.item ∈ U₀) := by
  constructor
  · intro h
    rcases mem_piOn₂.mp h with ⟨i, hi, hr⟩ | hr | hr
    · refine ⟨mem_piOn.mpr (Or.inl ⟨i, hi, instRules₂_sub hr⟩), fun hh y hy => ?_⟩
      have hia : i.a ∈ U₀ := by
        obtain ⟨_, _, ps, _, hr'⟩ := mem_instRules.mp (instRules₂_sub hr)
        rcases hr' with rfl | rfl <;> exact hh
      unfold instRules₂ at hr
      rw [memB_iff.mpr hia, Bool.cond_true] at hr
      obtain ⟨_, _, ps, hps, rfl | rfl⟩ := mem_instRules.mp hr
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        rw [Prem.recAtom_item]
        exact memB_iff.mp (List.mem_filter.mp (inRange_of_mem_choices hps pr hpr).2).2
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        exact memB_iff.mp (List.mem_filter.mp (inRange_of_mem_choices hps pr hpr).2).2
    · refine ⟨mem_piOn.mpr (Or.inr (Or.inl hr)), fun hh y hy => ?_⟩
      obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hh
      · rw [List.mem_singleton.mp hy]
        exact hh
    · refine ⟨mem_piOn.mpr (Or.inr (Or.inr hr)), fun hh y hy => ?_⟩
      obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr
      rw [List.mem_singleton.mp hy]
      exact hh
  · rintro ⟨h, hlow⟩
    rcases mem_piOn.mp h with ⟨i, hi, hr⟩ | hr | hr
    · refine mem_piOn₂.mpr (Or.inl ⟨i, hi, instRules₂_mem hr fun ha => hlow ?_⟩)
      obtain ⟨_, _, ps, _, rfl | rfl⟩ := mem_instRules.mp hr <;> exact ha
    · exact mem_piOn₂.mpr (Or.inr (Or.inl hr))
    · exact mem_piOn₂.mpr (Or.inr (Or.inr hr))

/-- Every rule of `piOn₂ σ U₀ U` is a rule of `piOn σ U`. -/
theorem piOn₂_sub (h : r ∈ piOn₂ σ U₀ U) : r ∈ piOn σ U := (mem_piOn₂_iff.mp h).1

/-- A rule of `piOn σ U` whose positive premises lie over `U₀` when its head does is a rule of
`piOn₂ σ U₀ U`. -/
theorem piOn₂_mem (h : r ∈ piOn σ U) (hlow : r.head.item ∈ U₀ → ∀ y ∈ r.pos, y.item ∈ U₀) :
    r ∈ piOn₂ σ U₀ U :=
  mem_piOn₂_iff.mpr ⟨h, hlow⟩

/-- A rule of `piOn₂ σ U₀ U` whose head lies over `U₀` has every premise over `U₀`, its negative
premise included. -/
theorem piOn₂_lower (h : r ∈ piOn₂ σ U₀ U) (hh : r.head.item ∈ U₀) :
    ∀ y ∈ r.pos ++ r.neg, y.item ∈ U₀ := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact (mem_piOn₂_iff.mp h).2 hh y hy
  · rcases piOn_neg (piOn₂_sub h) with hn | ⟨b, p, a, hha, hn⟩
    · rw [hn] at hy
      cases hy
    · rw [hn, List.mem_singleton] at hy
      subst hy
      rw [hha] at hh
      exact hh

/-- A rule of `pi σ Q` is a rule of `piOn σ (univ σ Q)`. -/
theorem pi_sub {Q : List (Item N)} (h : r ∈ pi σ Q) : r ∈ piOn σ (univ σ Q) := piOn₂_sub h

theorem piOn₂_coll_mem {b : N} {a : Item N} (hb : b ∈ σ.alg.bounds) (ha : a ∈ U) :
    (⟨.coll b a, [.record b .pos a, .record b .neg a], []⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U :=
  mem_piOn₂.mpr (Or.inr (Or.inl (mem_collRules.mpr ⟨b, hb, a, ha, rfl⟩)))

theorem piOn₂_obs_mem {b b' : N} {a : Item N} (hb : b ∈ σ.alg.bounds) (hb' : b' ∈ σ.alg.bounds)
    (hr : σ.alg.refines b' b = true) (ha : a ∈ U) :
    (⟨.obs b a, [.coll b' a], []⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U :=
  mem_piOn₂.mpr (Or.inr (Or.inr (mem_obsRules.mpr ⟨b, hb, a, ha, b', hb', hr, rfl⟩)))

/-- `piOn_live_twin` for `piOn₂`: the `rec` twin of a `live` rule has the same premises, so it
survives the stratification whenever the `live` rule does. -/
theorem piOn₂_live_twin {b : N} {p : Pol} {a : Item N} (h : r ∈ piOn₂ σ U₀ U)
    (hh : r.head = .live b p a) :
    ∃ ps : List (Prem N), (∀ pr ∈ ps, pr.b ∈ σ.alg.bounds ∧ pr.a ∈ U) ∧
      r.pos = ps.map Prem.liveAtom ∧ r.neg = [.obs b a] ∧
      (⟨.record b p a, ps.map Prem.recAtom, []⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U := by
  obtain ⟨ps, hrange, hps, hneg, htwin⟩ := piOn_live_twin (piOn₂_sub h) hh
  refine ⟨ps, hrange, hps, hneg, piOn₂_mem htwin fun ha y hy => ?_⟩
  have hlow := (mem_piOn₂_iff.mp h).2 (by rw [hh]; exact ha)
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
  rw [Prem.recAtom_item]
  exact hlow pr.liveAtom (by rw [hps]; exact List.mem_map_of_mem hpr)

end Strata

end ULFormal.Pi
