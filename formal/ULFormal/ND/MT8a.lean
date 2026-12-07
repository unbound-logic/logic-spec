import ULFormal.ND.Kripke

/-!
# MT-8a for the proof checker

`spec/metatheory.md` MT-8a, read for the checker model of `ND/Check.lean`.

* **No excluded middle, no double negation elimination, no ex falso in `UL-Core` and
  `UL-Minimal`.** `chk_mt8a_no_lem`, `chk_mt8a_no_dne`, `chk_mt8a_no_dne_open`, `chk_mt8a_no_efq`:
  no accepted derivation concludes `+(A ∨ ~A)`, `+(((A → ⊥) → ⊥) → A)` or `+(⊥ → A)`, nor `+A` under
  the assumption `(A → ⊥) → ⊥`, for an atom `A` of a relation `r` that no ground the derivation
  requires names outside a reflection. The countermodel `M₁ r` has one world; `r` is forced in
  neither polarity, every other atom, `⊥` included, in both, and every negative compound
  (`safe_forces`: every item that does not name `r` is forced both ways).
  - The condition on the grounds cannot go: with a `Live` `+A` the checker accepts `A ∨ ~A`
    (reproduction repro-refl-intro-excluded-middle). Neither can the exclusion of reflections from `A`: `refl-intro` decides a
    reflection, so the checker accepts `R ∨ ~R` for it (repro-refl-intro-excluded-middle).
* **`UL-Intuitionistic` stays intuitionistic.** `chk_mt8a_int_no_lem`, `chk_mt8a_int_no_wlem`,
  `chk_mt8a_int_no_dne`: in every mode, a derivation that requires no ground concludes neither
  `+(A ∨ ~A)`, nor `+(A ∨ (A → ⊥))`, nor `+(((A → ⊥) → ⊥) → A)`, for any atom `A`. The countermodel
  `M₂ r` has two worlds and forces `+⊥` at neither.
* **The separation.** `chk_mt8a_efq`: under `UL-Intuitionistic` the checker accepts
  `→I(⊥ ⊢ ⊥E A)`, concluding `+(⊥ → A)` for every item `A` on a declared boundary.
* **Admission.** `chk_mt8a_admit_no_exfalso`: `admitDerivation` never admits a derivation that
  uses `ex-falso-bottom`.
-/

namespace ULFormal.ND

open ULFormal.Pi

variable {N : Type} [DecidableEq N]

/-- A relational atom of `r` occurs in the item outside a reflection. -/
def _root_.ULFormal.Pi.Item.namesRel (r : N) : Item N → Bool
  | .atom s _ => decide (s = r)
  | .flip a => a.namesRel r
  | .and a c => a.namesRel r || c.namesRel r
  | .or a c => a.namesRel r || c.namesRel r
  | .imp a c => a.namesRel r || c.namesRel r
  | .quant _ _ body => body.namesRel r
  | .quantC _ _ body δ => body.namesRel r || δ.namesRel r
  | _ => false

/-- The erased item names `r`. -/
def Form.namesRel (r : N) : Form N → Bool
  | .rel s => decide (s = r)
  | .flip a => a.namesRel r
  | .and a c => a.namesRel r || c.namesRel r
  | .or a c => a.namesRel r || c.namesRel r
  | .imp a c => a.namesRel r || c.namesRel r
  | _ => false

theorem namesRel_erase (r : N) (a : Item N) (h : a.namesRel r = false) :
    (erase a).namesRel r = false := by
  induction a with
  | atom => simpa [Item.namesRel, erase, Form.namesRel] using h
  | flip a ih => exact ih h
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
    simp only [Item.namesRel, Bool.or_eq_false_iff] at h
    simp only [erase, Form.namesRel, iha h.1, ihc h.2, Bool.or_self]
  | quant q d body ih => exact ih h
  | quantC q d body δ ihb ihδ =>
    simp only [Item.namesRel, Bool.or_eq_false_iff] at h
    cases q <;> simp only [erase, Form.namesRel, ihb h.1, ihδ h.2, Bool.or_self]
  | _ => rfl

/-! ## The countermodel `M₁` -/

/-- One world; `r` is forced in neither polarity, everything else in both. -/
def M₁ (r : N) : Model N where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  pos _ f := f ≠ .rel r
  neg _ f := f ≠ .rel r
  pos_mono _ _ _ _ h := h
  neg_mono _ _ _ _ h := h

/-- Every erased item that does not name `r` is forced in both polarities by `M₁ r`. -/
theorem safe_forces (r : N) (f : Form N) (h : f.namesRel r = false) :
    ∀ p (w : (M₁ r).W), Forces (M₁ r) w p f := by
  induction f with
  | rel s =>
    have hs : s ≠ r := by simpa [Form.namesRel] using h
    intro p w; cases p <;> exact fun he => hs (Form.rel.inj he)
  | bot => intro p w; cases p <;> exact fun he => nomatch he
  | eq =>
    intro p w; cases p
    · exact trivial
    · exact fun he => nomatch he
  | refl => intro p w; cases p <;> exact fun he => nomatch he
  | ref => intro p w; cases p <;> exact fun he => nomatch he
  | flip a ih => intro p w; cases p <;> exact ih h _ w
  | and a c iha ihc =>
    simp only [Form.namesRel, Bool.or_eq_false_iff] at h
    intro p w; cases p
    · exact ⟨iha h.1 _ w, ihc h.2 _ w⟩
    · exact fun he => nomatch he
  | or a c iha ihc =>
    simp only [Form.namesRel, Bool.or_eq_false_iff] at h
    intro p w; cases p
    · exact .inl (iha h.1 _ w)
    · exact fun he => nomatch he
  | imp a c iha ihc =>
    simp only [Form.namesRel, Bool.or_eq_false_iff] at h
    intro p w; cases p
    · exact fun v _ _ => ihc h.2 _ v
    · exact fun he => nomatch he

omit [DecidableEq N] in
theorem M₁_rel (r : N) (p : Pol) (w : (M₁ r).W) : ¬ Forces (M₁ r) w p (.rel r) := by
  cases p <;> exact fun h => h rfl

omit [DecidableEq N] in
theorem M₁_bot (r : N) (w : (M₁ r).W) : Forces (M₁ r) w .pos .bot := fun he => nomatch he

omit [DecidableEq N] in
theorem M₁_refl (env : Env N) (r : N) : ReflForced env (M₁ r) := by
  intro a h hst _ w
  cases a with
  | refl lv st b j t => cases h <;> exact fun he => nomatch he
  | _ => simp [Item.isStagedRefl] at hst

variable [Ord N]

/-- The judgment of an accepted derivation, in a mode without `⊥E`, is forced by `M₁ r` when no
ground it requires names `r`. -/
theorem M₁_forces {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hm : m ≠ .int) {r : N}
    (hr : ∀ g ∈ c.grounds, g.item.namesRel r = false) : Forces (M₁ r) () c.p (erase c.item) :=
  verify_sound h (M₁ r) (fun h => absurd h hm) (M₁_refl env r)
    (fun g hg w => safe_forces r _ (namesRel_erase r _ (hr g hg)) _ w) ()

/-- **MT-8a, no excluded middle** (`UL-Core`, `UL-Minimal`). -/
theorem chk_mt8a_no_lem {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hm : m ≠ .int) {r : N} (roles : List (N × Term N))
    (hr : ∀ g ∈ c.grounds, g.item.namesRel r = false) :
    ¬ (c.p = .pos ∧ c.item = .or (.atom r roles) (.flip (.atom r roles))) := by
  rintro ⟨hp, hi⟩
  have := M₁_forces h hm hr
  rw [hp, hi] at this
  rcases this with h | h
  · exact M₁_rel r .pos () h
  · exact M₁_rel r .neg () h

/-- **MT-8a, no double negation elimination** (`UL-Core`, `UL-Minimal`). -/
theorem chk_mt8a_no_dne {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hm : m ≠ .int) {r : N} (roles : List (N × Term N))
    (hr : ∀ g ∈ c.grounds, g.item.namesRel r = false) :
    ¬ (c.p = .pos ∧ c.item = .imp (.imp (.imp (.atom r roles) .bot) .bot) (.atom r roles)) := by
  rintro ⟨hp, hi⟩
  have := M₁_forces h hm hr
  rw [hp, hi] at this
  exact M₁_rel r .pos () (this () trivial (fun _ _ _ => M₁_bot r ()))

/-- **MT-8a, no double negation elimination**, in its open form: no accepted derivation concludes
`+A` under the assumption `(A → ⊥) → ⊥` (`UL-Core`, `UL-Minimal`). -/
theorem chk_mt8a_no_dne_open {env : Env N} {m : Mode} {E : Scope N} {n : Proof N} {c : Concl N}
    {i b : N} {r : N} {roles : List (N × Term N)}
    (h : check env m [(i, (b, .imp (.imp (.atom r roles) .bot) .bot))] E n = .ok c)
    (hm : m ≠ .int) (hr : ∀ g ∈ c.grounds, g.item.namesRel r = false) :
    ¬ (c.p = .pos ∧ c.item = .atom r roles) := by
  rintro ⟨hp, hi⟩
  have := check_sound h (M₁ r) (fun h => absurd h hm) (M₁_refl env r)
    (fun g hg w => safe_forces r _ (namesRel_erase r _ (hr g hg)) _ w) ()
    (by
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact fun _ _ _ => M₁_bot r ())
  rw [hp, hi] at this
  exact M₁_rel r .pos () this

/-- **MT-8a, no ex falso without `⊥E`** (`UL-Core`, `UL-Minimal`). -/
theorem chk_mt8a_no_efq {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hm : m ≠ .int) {r : N} (roles : List (N × Term N))
    (hr : ∀ g ∈ c.grounds, g.item.namesRel r = false) :
    ¬ (c.p = .pos ∧ c.item = .imp .bot (.atom r roles)) := by
  rintro ⟨hp, hi⟩
  have := M₁_forces h hm hr
  rw [hp, hi] at this
  exact M₁_rel r .pos () (this () trivial (M₁_bot r ()))

/-! ## The countermodel `M₂`, intuitionistic -/

/-- The erased item is a reflection. -/
def Form.isRefl : Form N → Bool
  | .refl .. => true
  | _ => false

/-- Two worlds `false ≤ true`; `r` is forced positively at `true` only; reflections are forced in
both polarities; nothing else is forced, `+⊥` nowhere. -/
def M₂ (r : N) : Model N where
  W := Bool
  le u v := u = false ∨ v = true
  le_refl u := by cases u <;> simp
  le_trans u v w h₁ h₂ := by cases u <;> cases v <;> cases w <;> simp_all
  pos w f := (f = .rel r ∧ w = true) ∨ f.isRefl = true
  neg _ f := f.isRefl = true
  pos_mono u v f h hf := by
    rcases hf with ⟨hf, hu⟩ | hf
    · subst hu; rcases h with h | h
      · exact nomatch h
      · exact .inl ⟨hf, h⟩
    · exact .inr hf
  neg_mono _ _ _ _ h := h

omit [DecidableEq N] [Ord N] in
theorem M₂_int (r : N) : (M₂ r).Int := by
  intro w h
  rcases h with ⟨h, _⟩ | h
  · exact nomatch h
  · exact nomatch h

omit [DecidableEq N] [Ord N] in
theorem M₂_refl (env : Env N) (r : N) : ReflForced env (M₂ r) := by
  intro a h hst _ w
  cases a with
  | refl lv st b j t =>
    cases h
    · exact (rfl : Form.isRefl (.refl lv st b j (erase t)) = true)
    · exact .inr rfl
  | _ => simp [Item.isStagedRefl] at hst

omit [DecidableEq N] [Ord N] in
theorem M₂_rel_false (r : N) (p : Pol) : ¬ Forces (M₂ r) false p (.rel r) := by
  cases p
  · rintro (⟨_, h⟩ | h) <;> exact nomatch h
  · exact fun h => nomatch h

omit [DecidableEq N] [Ord N] in
theorem M₂_bot (r : N) (w : Bool) : ¬ Forces (M₂ r) w .pos .bot := M₂_int r w

omit [DecidableEq N] [Ord N] in
/-- `+(A → ⊥)` holds at no world of `M₂ r`. -/
theorem M₂_neg (r : N) (roles : List (N × Term N)) (w : Bool) :
    ¬ Forces (M₂ r) w .pos (erase (.imp (.atom r roles) .bot)) :=
  fun h => M₂_bot r true (h true (by cases w <;> simp [M₂]) (.inl ⟨rfl, rfl⟩))

theorem M₂_forces {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hg : c.grounds = []) (r : N) :
    Forces (M₂ r) false c.p (erase c.item) :=
  verify_sound h (M₂ r) (fun _ => M₂_int r) (M₂_refl env r) (by simp [hg]) false

/-- **MT-8a, `UL-Intuitionistic` has no excluded middle**: in every mode, no derivation that
requires no ground concludes `+(A ∨ ~A)`. -/
theorem chk_mt8a_int_no_lem {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hg : c.grounds = []) (r : N) (roles : List (N × Term N)) :
    ¬ (c.p = .pos ∧ c.item = .or (.atom r roles) (.flip (.atom r roles))) := by
  rintro ⟨hp, hi⟩
  have := M₂_forces h hg r
  rw [hp, hi] at this
  rcases this with h | h
  · exact M₂_rel_false r .pos h
  · exact M₂_rel_false r .neg h

/-- In every mode, no derivation that requires no ground concludes `+(A ∨ (A → ⊥))`. -/
theorem chk_mt8a_int_no_wlem {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hg : c.grounds = []) (r : N) (roles : List (N × Term N)) :
    ¬ (c.p = .pos ∧ c.item = .or (.atom r roles) (.imp (.atom r roles) .bot)) := by
  rintro ⟨hp, hi⟩
  have := M₂_forces h hg r
  rw [hp, hi] at this
  rcases this with h | h
  · exact M₂_rel_false r .pos h
  · exact M₂_neg r roles false h

/-- In every mode, no derivation that requires no ground concludes `+(((A → ⊥) → ⊥) → A)`. -/
theorem chk_mt8a_int_no_dne {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : verify env m n = .ok c) (hg : c.grounds = []) (r : N) (roles : List (N × Term N)) :
    ¬ (c.p = .pos ∧ c.item = .imp (.imp (.imp (.atom r roles) .bot) .bot) (.atom r roles)) := by
  rintro ⟨hp, hi⟩
  have := M₂_forces h hg r
  rw [hp, hi] at this
  exact M₂_rel_false r .pos
    (this false (by simp [M₂]) (fun v _ hv => absurd hv (M₂_neg r roles v)))

/-! ## The separation and admission -/

/-- `→I(⊥ ⊢ ⊥E A)` on `B`, with assumption identifier `i`. -/
def efqNode (B i : N) (A : Item N) : Proof N := .impI B i .bot (.efq (.assume i B) A)

/-- **MT-8a, the separation**: `UL-Intuitionistic` accepts `⊥ → A` for every item `A` that names
declared boundaries only, on a declared boundary `B` that refines itself, when the mode
precondition holds. -/
theorem chk_mt8a_efq {env : Env N} {B i : N} {A : Item N} (hB : env.declared B)
    (hBB : env.refines B B) (hA : ∀ d ∈ A.boundaries, env.declared d)
    (hpre : env.monotone ∧ env.collisionFree) :
    verify env .int (efqNode B i A) = .ok ⟨B, .pos, .imp .bot A, [], []⟩ := by
  simp [verify, efqNode, check, req, Proof.introduced, Proof.nodes, Proof.introducedHere,
    Item.boundaries, hB, hBB, hpre, List.lookup, bind, Except.bind]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]

/-- **MT-8a, admission**: `admitDerivation` admits no derivation that uses `ex-falso-bottom`. -/
theorem chk_mt8a_admit_no_exfalso {env : Env N} {m : Mode} {n : Proof N} {c : Concl N}
    (h : admitDerivation env m n = .ok c) : n.usesExFalso = false := by
  simp only [admitDerivation, bind_ok, req_ex] at h
  obtain ⟨_, _, h, _⟩ := h
  exact h

end ULFormal.ND
