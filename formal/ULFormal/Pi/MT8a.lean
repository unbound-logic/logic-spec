import ULFormal.Pi.MT3

/-!
# MT-8a part 1 for `Π(Σ)`

`spec/metatheory.md` MT-8a, its semantic half, read for the program of `spec/core.md` §5 item 14:
in every state with `No-Gluts` (no `coll` atom true or undefined in the well-founded model,
whatever `Q`), and whatever the state's history, no record is obstructed and a record is present
exactly when it is `Live`. So Quarantine never triggers, and every rule instance of item 14 whose
premises are present fires, `Scoped Cut` among them; a Cut still needs its two boundaries known to
overlap, since only such instances are rules of `Π(Σ)`.

* `pi_mt8a_live_iff_record`: `live(B, p, A)` is true exactly when `rec(B, p, A)` is.
* `pi_mt8a_no_quarantine`: the model is two-valued, every `obs` atom is false (MT-1 (3)), and every
  present record is `Live`.
* `pi_mt8a_fires`: the conclusion of a `rec` rule whose body holds is present and `Live`.
* `pi_mt8a_no_pos_bot`: no record `+⊥` is present (with MT-3, `pi_mt3_bot_not_live`).

Each is proved for every stratified program `piOn₂ σ U₀ U` and read for `pi σ Q` under its own
name. The proof: by MT-1 (3) the true atoms are those of the least model with every `not obs(…)`
literal deleted, and there every `live` rule has a `rec` twin with the same premises
(`piOn₂_live_twin`) and every `rec` rule a `live` twin (`piOn₂_rec_twin`), so an induction on
derivations carries each atom to its twin.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N] [Ord N] {σ : State N} {U₀ U : List (Item N)}

/-- **The `live` twin of a `rec` rule.** A rule for `rec(B, p, A)` is the `rec` rule of an
instance, so `Π(Σ)` also holds the `live` rule with the same premises, each as `live`. -/
theorem piOn₂_rec_twin {r : Rule (PiAtom N)} {b : N} {p : Pol} {a : Item N}
    (h : r ∈ piOn₂ σ U₀ U) (hh : r.head = .record b p a) :
    ∃ ps : List (Prem N), r.pos = ps.map Prem.recAtom ∧
      (⟨.live b p a, ps.map Prem.liveAtom, [.obs b a]⟩ : Rule (PiAtom N)) ∈ piOn₂ σ U₀ U := by
  have hsub := piOn₂_sub h
  rcases mem_piOn.mp hsub with ⟨i, hi, hr⟩ | hr | hr
  · obtain ⟨hb, ha, ps, hps, hr'⟩ := mem_instRules.mp hr
    rcases hr' with rfl | rfl
    · cases hh
      refine ⟨ps, rfl, piOn₂_mem ?_ fun hia y hy => ?_⟩
      · exact mem_piOn.mpr (Or.inl ⟨i, hi, mem_instRules.mpr ⟨hb, ha, ps, hps, Or.inr rfl⟩⟩)
      · have hlow := (mem_piOn₂_iff.mp h).2 hia
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        have := hlow pr.recAtom (List.mem_map_of_mem hpr)
        rwa [Prem.recAtom_item] at this
    · cases hh
  · obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr
    cases hh
  · obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr
    cases hh

/-- In the program with `not obs(…)` deleted, `live(B, p, A)` and `rec(B, p, A)` are derived
together. -/
theorem piOn₂_derivable_twins (x : PiAtom N) (hx : Derivable (piOn₂ σ U₀ U) [] x) :
    (∀ b p a, x = .live b p a → Derivable (piOn₂ σ U₀ U) [] (.record b p a)) ∧
      (∀ b p a, x = .record b p a → Derivable (piOn₂ σ U₀ U) [] (.live b p a)) := by
  induction hx with
  | rule r hr _ hpos ih =>
    refine ⟨fun b p a hh => ?_, fun b p a hh => ?_⟩
    · obtain ⟨ps, _, hps, _, htwin⟩ := piOn₂_live_twin hr hh
      refine .rule _ htwin (fun _ h => nomatch h) fun y hy => ?_
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
      have hl : pr.liveAtom ∈ r.pos := by rw [hps]; exact List.mem_map_of_mem hpr
      cases hlive : pr.live
      · have : pr.recAtom = .record pr.b pr.p pr.a := by simp [Prem.recAtom, hlive]
        rw [this]
        exact (ih _ hl).1 _ _ _ rfl
      · have : pr.recAtom = pr.liveAtom := by simp [Prem.recAtom, Prem.liveAtom, hlive]
        rw [this]
        exact hpos _ hl
    · obtain ⟨ps, hps, htwin⟩ := piOn₂_rec_twin hr hh
      refine .rule _ htwin (fun _ _ h => nomatch h) fun y hy => ?_
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
      have hl : pr.recAtom ∈ r.pos := by rw [hps]; exact List.mem_map_of_mem hpr
      cases hlive : pr.live
      · have : pr.recAtom = .record pr.b pr.p pr.a := by simp [Prem.recAtom, hlive]
        rw [this] at hl
        exact (ih _ hl).2 _ _ _ rfl
      · have : pr.recAtom = pr.liveAtom := by simp [Prem.recAtom, Prem.liveAtom, hlive]
        rw [this] at hl
        exact hpos _ hl

/-- **MT-8a (1), `Live` exactly when present**, for every stratified program. -/
theorem piOn₂_mt8a_live_iff_record {M : Interp (PiAtom N)} (hM : IsWFM (piOn₂ σ U₀ U) M)
    (hcoll : ∀ b a, M.fls (.coll b a)) (b : N) (p : Pol) (a : Item N) :
    M.tru (.live b p a) ↔ M.tru (.record b p a) := by
  obtain ⟨_, _, ht, _⟩ := piOn₂_mt1_collision_free hM hcoll
  rw [ht, ht, mem_leastModel, mem_leastModel]
  exact ⟨fun h => (piOn₂_derivable_twins _ h).1 _ _ _ rfl,
    fun h => (piOn₂_derivable_twins _ h).2 _ _ _ rfl⟩

/-- **MT-8a (1) for `Π(Σ)`, `Live` exactly when present**: under `No-Gluts`, `live(B, p, A)` is
true in the well-founded model exactly when `rec(B, p, A)` is. -/
theorem pi_mt8a_live_iff_record {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) (hcoll : ∀ b a, M.fls (.coll b a)) (b : N) (p : Pol) (a : Item N) :
    M.tru (.live b p a) ↔ M.tru (.record b p a) :=
  piOn₂_mt8a_live_iff_record hM hcoll b p a

/-- **MT-8a (1), no Quarantine**, for every stratified program. -/
theorem piOn₂_mt8a_no_quarantine {M : Interp (PiAtom N)} (hM : IsWFM (piOn₂ σ U₀ U) M)
    (hcoll : ∀ b a, M.fls (.coll b a)) :
    M.TwoValued ∧ (∀ b a, M.fls (.obs b a)) ∧
      ∀ b p a, M.tru (.record b p a) → M.tru (.live b p a) := by
  obtain ⟨h2, hobs, _, _⟩ := piOn₂_mt1_collision_free hM hcoll
  exact ⟨h2, hobs, fun b p a => (piOn₂_mt8a_live_iff_record hM hcoll b p a).2⟩

/-- **MT-8a (1) for `Π(Σ)`, no Quarantine**: under `No-Gluts` the well-founded model is
two-valued, no record is obstructed, and every present record is `Live`. -/
theorem pi_mt8a_no_quarantine {Q : List (Item N)} {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) (hcoll : ∀ b a, M.fls (.coll b a)) :
    M.TwoValued ∧ (∀ b a, M.fls (.obs b a)) ∧
      ∀ b p a, M.tru (.record b p a) → M.tru (.live b p a) :=
  piOn₂_mt8a_no_quarantine hM hcoll

/-- **MT-8a (1), every instance fires**, for every stratified program. -/
theorem piOn₂_mt8a_fires {M : Interp (PiAtom N)} (hM : IsWFM (piOn₂ σ U₀ U) M)
    (hcoll : ∀ b a, M.fls (.coll b a)) {r : Rule (PiAtom N)} (hr : r ∈ piOn₂ σ U₀ U)
    {b : N} {p : Pol} {a : Item N} (hh : r.head = .record b p a) (hpos : ∀ y ∈ r.pos, M.tru y) :
    M.tru (.record b p a) ∧ M.tru (.live b p a) := by
  obtain ⟨_, _, ht, _⟩ := piOn₂_mt1_collision_free hM hcoll
  obtain ⟨ps, hps, _⟩ := piOn₂_rec_twin hr hh
  have hneg : r.neg = [] := by
    rcases mem_piOn.mp (piOn₂_sub hr) with ⟨i, _, hr'⟩ | hr' | hr'
    · obtain ⟨_, _, ps', _, rfl | rfl⟩ := mem_instRules.mp hr'
      · rfl
      · cases hh
    · obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr'
      cases hh
    · obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr'
      cases hh
  have hd : Derivable (piOn₂ σ U₀ U) [] (.record b p a) := by
    rw [← hh]
    exact .rule r hr (fun _ h => by rw [hneg] at h; nomatch h)
      fun y hy => mem_leastModel.mp ((ht y).mp (hpos y hy))
  have hrec : M.tru (.record b p a) := (ht _).mpr (mem_leastModel.mpr hd)
  exact ⟨hrec, (piOn₂_mt8a_live_iff_record hM hcoll b p a).2 hrec⟩

/-- **MT-8a (1) for `Π(Σ)`, every instance fires**: under `No-Gluts`, the conclusion of every
`rec` rule of `Π(Σ)` whose body holds, a rule instance of item 14 whose premises are present
(`Scoped Cut` among them), is present and `Live`. -/
theorem pi_mt8a_fires {Q : List (Item N)} {M : Interp (PiAtom N)} (hM : IsWFM (pi σ Q) M)
    (hcoll : ∀ b a, M.fls (.coll b a)) {r : Rule (PiAtom N)} (hr : r ∈ pi σ Q) {b : N} {p : Pol}
    {a : Item N} (hh : r.head = .record b p a) (hpos : ∀ y ∈ r.pos, M.tru y) :
    M.tru (.record b p a) ∧ M.tru (.live b p a) :=
  piOn₂_mt8a_fires hM hcoll hr hh hpos

/-- **MT-8a (2), no record `+⊥`**, for every stratified program. -/
theorem piOn₂_mt8a_no_pos_bot (hrefl : ∀ b ∈ σ.alg.bounds, σ.alg.refines b b = true)
    {M : Interp (PiAtom N)} (hM : IsWFM (piOn₂ σ U₀ U) M) (hcoll : ∀ b a, M.fls (.coll b a))
    (b : N) : ¬ M.tru (.record b .pos .bot) := fun h =>
  piOn₂_mt3_bot_not_live hrefl hM b ((piOn₂_mt8a_live_iff_record hM hcoll b .pos .bot).2 h)

/-- **MT-8a (2) for `Π(Σ)`, no record `+⊥`**: under `No-Gluts` no record `+⊥` is present, `Live`
or not (with `pi_mt3_bot_not_live`). -/
theorem pi_mt8a_no_pos_bot {Q : List (Item N)}
    (hrefl : ∀ b ∈ σ.alg.bounds, σ.alg.refines b b = true) {M : Interp (PiAtom N)}
    (hM : IsWFM (pi σ Q) M) (hcoll : ∀ b a, M.fls (.coll b a)) (b : N) :
    ¬ M.tru (.record b .pos .bot) :=
  piOn₂_mt8a_no_pos_bot hrefl hM hcoll b

end ULFormal.Pi
