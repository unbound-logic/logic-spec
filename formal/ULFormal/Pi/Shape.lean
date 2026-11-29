import ULFormal.Pi.Program

/-!
# The shape of `Π(Σ)`

The facts about the rules of `Π(Σ)` that the metatheory reads off item 14's program, proved for
`piOn σ U` with any list `U` of items; `pi σ Q` is `piOn σ (univ σ Q)` by definition, so each
applies to it. None depends on which instances the table of item 14 yields, only on how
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

theorem pi_eq (σ : State N) (Q : List (Item N)) : pi σ Q = piOn σ (univ σ Q) := rfl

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

end ULFormal.Pi
