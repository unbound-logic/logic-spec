import ULFormal.Pi.Valuation
import ULFormal.Pi.MT3
import ULFormal.Pi.MT4

/-!
# MT-9b for `Π(Σ)`: bases that agree with cell valuations never collide

MT-9b (`spec/metatheory.md`) gives each cell `c` of a list of cells an assignment `v₀ c` of truth
values to atoms and congruence items, extended to every item by `Item.val` (`cellVal`), and asks
four things of `Σ`:

1. **Coverage** (`Coverage`): every boundary of `𝔅(Σ)` has a cell below it, and every cell below the
   target of a witnessed cover refines one of the cover's cells. The cells are boundaries of
   `𝔅(Σ)`.
2. **Valuations** (`CellValuations.perm`): `v₀ c` does not depend on the order in which an atom lists
   its roles.
3. **Congruence** (`CellValuations`): the pairs related by `≈_D` under `v₀ c` form a symmetric,
   transitive relation; when `c ⊑ D` it is reflexive on `Dom(D)`, and substitutive in every
   relation native to `D` when `c` lies below a boundary `B ⊑ D` of `𝔅(Σ)`.
4. **Agreement on every boundary** (`Agrees`): every base observation, incompatibility,
   structural collapse and recorded theorem in force on a boundary `B` agrees with `v^c` on every
   cell `c ⊑ B`.

Under the laws `TransOn` and `MeetBelow` of item 4, it concludes, for the well-founded model of
`Π(Σ)` over any universe:

* (a) **Soundness** (`piOn_mt9b_soundness`): a `rec` atom that is not false is sound, that is,
  every cell below its boundary values its item by its polarity.
* (b) **No-Gluts** (`piOn_mt9b_no_gluts`): every `coll` atom is false, so the model is two-valued
  and every `obs` atom is false (MT-1 (3), `piOn_mt1_collision_free`).
* (c) **Closure** (`piOn_mt9b_closure`): with the facts `(c, v^c(A), A)` added for every cell `c`
  and every item `A` of the universe (`cellFacts`), (a) and (b) still hold, and those facts decide
  every item of the universe on every cell.

The proof goes through the rule table, not through the prose of `spec/core.md` §3. With every
`not obs(…)` premise read as satisfied, each rule takes sound premises to a sound head
(`instances_sound`, `piOn_rule_sound`), where a record is sound as in (a) and `coll(B, A)` is sound
when `B ∈ 𝔅(Σ)` and no cell lies below `B` (`AtomSound`). So every atom that is not false in the
well-founded model is sound (`piOn_derivable_sound`); a sound `coll` atom would contradict
Coverage. The proof does not assume (C4).

The statement reads `𝒞` as any list of cells that meets Coverage, so it covers the atomic cells of
MT-9b (`atomicCells`) among others. (c) also needs the cells to form an antichain, which the atomic
cells do (`atomicCells_atomic`), and `⊑` to be reflexive.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N]

/-! ## Polarities as truth values -/

/-- The truth value a polarity asserts: `1` for `+`, `0` for `-`. -/
def Pol.toBool : Pol → Bool
  | .pos => true
  | .neg => false

/-- The polarity that asserts a truth value. -/
def Pol.ofBool : Bool → Pol
  | true => .pos
  | false => .neg

theorem Pol.toBool_ofBool (x : Bool) : (Pol.ofBool x).toBool = x := by
  cases x <;> rfl

theorem Pol.toBool_opp (p : Pol) : p.opp.toBool = !p.toBool := by
  cases p <;> rfl

/-! ## Cell valuations and the hypotheses of MT-9b -/

/-- `v^c(a)`: the value of a closed item on cell `c`, for `Dom(D)` as `Σ` holds it. -/
def cellVal (A : BoundaryAlgebra N) (v₀ : N → Item N → Bool) (c : N) (a : Item N) : Bool :=
  Item.val (v₀ c) A.handles [] a

/-- The atomic cells of `𝔅(Σ)`: the boundaries with no sub-boundary in `𝔅(Σ)` other than
themselves. -/
def atomicCells (A : BoundaryAlgebra N) : List N :=
  A.bounds.filter fun c => A.bounds.all fun c' => !A.refines c' c || decide (c' = c)

theorem atomicCells_mem {A : BoundaryAlgebra N} {c : N} (h : c ∈ atomicCells A) : c ∈ A.bounds :=
  (List.mem_filter.mp h).1

/-- No atomic cell refines another. -/
theorem atomicCells_atomic {A : BoundaryAlgebra N} :
    ∀ c ∈ atomicCells A, ∀ c' ∈ atomicCells A, A.refines c' c = true → c' = c := by
  intro c hc c' hc' hr
  have h := List.all_eq_true.mp (List.mem_filter.mp hc).2 c' (atomicCells_mem hc')
  simp only [hr, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

/-- Hypothesis 1 of MT-9b, **Coverage**, for the list `cells`: the cells are boundaries of `𝔅(Σ)`;
every boundary of `𝔅(Σ)` has a cell below it; and every cell below the target of a witnessed cover
refines one of the cover's cells. -/
structure Coverage (A : BoundaryAlgebra N) (cells : List N) : Prop where
  mem : ∀ c ∈ cells, c ∈ A.bounds
  below : ∀ b ∈ A.bounds, ∃ c ∈ cells, A.refines c b = true
  cover : ∀ b ∈ A.bounds, ∀ cov ∈ A.covers b, ∀ c ∈ cells, A.refines c b = true →
    ∃ c' ∈ cov, A.refines c c' = true

/-- Hypotheses 2 and 3 of MT-9b. `v₀ c` does not depend on the order of an atom's roles; the
pairs it relates by `≈_D` form a symmetric, transitive relation, reflexive on `Dom(D)` when
`c ⊑ D`, and substitutive in every relation native to `D` when `c` lies below a boundary `B ⊑ D`
of `𝔅(Σ)`, which under the laws of item 4 is `c ⊑ D`.

`v₀ c` is a total function on items. The hypotheses are stated for every item, closed or not;
an assignment of the closed items that meets them there extends to one that meets them everywhere,
by valuing every item with a variable `0`. -/
structure CellValuations (A : BoundaryAlgebra N) (cells : List N) (v₀ : N → Item N → Bool) :
    Prop where
  perm : ∀ c ∈ cells, ∀ rel rs rs', List.Perm rs rs' → v₀ c (.atom rel rs) = v₀ c (.atom rel rs')
  symm : ∀ c ∈ cells, ∀ d t u, v₀ c (.equiv d t u) = true → v₀ c (.equiv d u t) = true
  trans : ∀ c ∈ cells, ∀ d t u w, v₀ c (.equiv d t u) = true → v₀ c (.equiv d u w) = true →
    v₀ c (.equiv d t w) = true
  refl : ∀ c ∈ cells, ∀ d ∈ A.bounds, A.refines c d = true → ∀ h ∈ A.handles d,
    v₀ c (.equiv d (.fvar h) (.fvar h)) = true
  subst : ∀ c ∈ cells, ∀ b ∈ A.bounds, ∀ d, A.refines c b = true → A.refines b d = true →
    ∀ rel, A.native d rel = true → ∀ t u roles rs, v₀ c (.equiv d t u) = true →
      rs ∈ oneReplacements t u roles → v₀ c (.atom rel rs) = v₀ c (.atom rel roles)

/-- Hypothesis 4 of MT-9b, **Agreement on every boundary**: every base observation, incompatibility,
structural collapse and recorded theorem in force on a boundary `B` agrees with `v^c` on every cell
`c ⊑ B`. An incompatibility lies on a boundary of `𝔅(Σ)`, as `checkState` requires. -/
structure Agrees (σ : State N) (cells : List N) (v₀ : N → Item N → Bool) : Prop where
  obs : ∀ o ∈ σ.observations, ∀ c ∈ cells, σ.alg.refines c o.b = true →
    cellVal σ.alg v₀ c o.item = o.p.toBool
  incomp : ∀ i ∈ σ.incompatibilities, i.b ∈ σ.alg.bounds ∧ ∀ c ∈ cells,
    σ.alg.refines c i.b = true → cellVal σ.alg v₀ c i.left = false ∨ cellVal σ.alg v₀ c i.right = false
  coll : ∀ k ∈ σ.collapses, ∀ c ∈ cells, σ.alg.refines c k.b = true →
    cellVal σ.alg v₀ c k.item = false
  thm : ∀ t ∈ σ.theorems, t.inForce σ = true → ∀ c ∈ cells, σ.alg.refines c t.b = true →
    cellVal σ.alg v₀ c t.item = t.p.toBool
  /-- A reflection value lies on every boundary, so it agrees with every cell. A reflection item is
  valued `0`, so this holds when every value is negative, and vacuously at object level `0`, where
  `(C2)` leaves no reflection item and so no value. -/
  refl : ∀ v ∈ σ.reflections, ∀ c ∈ cells, cellVal σ.alg v₀ c v.2 = v.1.toBool

/-! ## Values of the items the rules build -/

section Values

variable {A : BoundaryAlgebra N} {v₀ : N → Item N → Bool} {c : N}

omit [DecidableEq N] in
theorem cellVal_bot : cellVal A v₀ c .bot = false := rfl

omit [DecidableEq N] in
theorem cellVal_flip (a : Item N) : cellVal A v₀ c (.flip a) = !cellVal A v₀ c a := rfl

omit [DecidableEq N] in
theorem cellVal_and (a b : Item N) :
    cellVal A v₀ c (.and a b) = (cellVal A v₀ c a && cellVal A v₀ c b) := rfl

omit [DecidableEq N] in
theorem cellVal_or (a b : Item N) :
    cellVal A v₀ c (.or a b) = (cellVal A v₀ c a || cellVal A v₀ c b) := rfl

omit [DecidableEq N] in
theorem cellVal_imp (a b : Item N) :
    cellVal A v₀ c (.imp a b) = (!cellVal A v₀ c a || cellVal A v₀ c b) := rfl

omit [DecidableEq N] in
theorem cellVal_atom (rel : N) (roles : List (N × Term N)) :
    cellVal A v₀ c (.atom rel roles) = v₀ c (.atom rel roles) := by
  simp [cellVal, Item.val, Term.resolve_nil]

omit [DecidableEq N] in
theorem cellVal_equiv (d : N) (l r : Term N) :
    cellVal A v₀ c (.equiv d l r) = v₀ c (.equiv d l r) := by
  simp [cellVal, Item.val, Term.resolve_nil]

variable [Ord N]

omit [DecidableEq N] in
theorem cellVal_canon
    (hperm : ∀ rel rs rs', List.Perm rs rs' → v₀ c (.atom rel rs) = v₀ c (.atom rel rs'))
    (a : Item N) : cellVal A v₀ c a.canon = cellVal A v₀ c a :=
  Item.val_canon A.handles hperm a []

omit [DecidableEq N] in
theorem cellVal_open
    (hperm : ∀ rel rs rs', List.Perm rs rs' → v₀ c (.atom rel rs) = v₀ c (.atom rel rs'))
    (body : Item N) (h : N) :
    cellVal A v₀ c (body.open h).canon = Item.val (v₀ c) A.handles [h] body := by
  rw [cellVal_canon hperm]
  exact Item.val_open _ _ body h

end Values

/-! ## Sound atoms and sound instances -/

section Sound

variable (A : BoundaryAlgebra N) (cells : List N) (v₀ : N → Item N → Bool)

/-- The record `(b, p, a)` is sound: every cell below `b` values `a` by `p`. -/
def RecSound (b : N) (p : Pol) (a : Item N) : Prop :=
  ∀ c ∈ cells, A.refines c b = true → cellVal A v₀ c a = p.toBool

/-- A sound atom of `Π(Σ)`: a sound record for `rec` and `live`; for `coll(B, A)`, `B ∈ 𝔅(Σ)` and
no cell below `B`; any `obs` atom. -/
def AtomSound : PiAtom N → Prop
  | .record b p a => RecSound A cells v₀ b p a
  | .live b p a => RecSound A cells v₀ b p a
  | .coll b _ => b ∈ A.bounds ∧ ∀ c ∈ cells, A.refines c b = true → False
  | .obs _ _ => True

/-- A rule instance is sound when, with its conclusion on a boundary of `𝔅(Σ)`, a sound
alternative for each requirement gives a sound conclusion. -/
def Inst.Sound (i : Inst N) : Prop :=
  i.b ∈ A.bounds → (∀ alts ∈ i.reqs, ∃ alt ∈ alts, ∀ pr ∈ alt, RecSound A cells v₀ pr.b pr.p pr.a) →
    RecSound A cells v₀ i.b i.p i.a

end Sound

/-- Every choice of `choices L` holds an alternative of each requirement of `L`. -/
theorem choices_sub {α : Type} :
    ∀ {L : List (List (List α))} {ps : List α}, ps ∈ choices L →
      ∀ alts ∈ L, ∃ alt ∈ alts, ∀ x ∈ alt, x ∈ ps
  | [], _, _, _, h => absurd h List.not_mem_nil
  | alts :: rest, _, h, alts', h' => by
      obtain ⟨alt, halt, hps⟩ := List.mem_flatMap.mp h
      obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hps
      rcases List.mem_cons.mp h' with rfl | h'
      · exact ⟨alt, halt, fun x hx => List.mem_append_left _ hx⟩
      · obtain ⟨alt', h1, h2⟩ := choices_sub hqs alts' h'
        exact ⟨alt', h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩

section Families

variable {A : BoundaryAlgebra N} {cells : List N} {v₀ : N → Item N → Bool}

omit [DecidableEq N] in
theorem sound_nil {b : N} {p : Pol} {a : Item N} (h : b ∈ A.bounds → RecSound A cells v₀ b p a) :
    Inst.Sound A cells v₀ ⟨b, p, a, []⟩ :=
  fun hb _ => h hb

omit [DecidableEq N] in
/-- An instance whose requirements are single premises. -/
theorem sound_each {b : N} {p : Pol} {a : Item N} {ps : List (Prem N)}
    (h : b ∈ A.bounds → (∀ pr ∈ ps, RecSound A cells v₀ pr.b pr.p pr.a) → RecSound A cells v₀ b p a) :
    Inst.Sound A cells v₀ ⟨b, p, a, each ps⟩ := by
  intro hb hreq
  apply h hb
  intro pr hpr
  obtain ⟨alt, halt, hall⟩ := hreq [[pr]] (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
  rw [List.mem_singleton.mp halt] at hall
  exact hall pr (List.mem_singleton_self _)

omit [DecidableEq N] in
/-- An instance whose requirements are single premises on its own boundary: soundness is a
statement about each cell below that boundary. -/
theorem sound_each_same {b : N} {p : Pol} {a : Item N} {ps : List (Prem N)}
    (hps : ∀ pr ∈ ps, pr.b = b)
    (h : ∀ c ∈ cells, A.refines c b = true →
      (∀ pr ∈ ps, cellVal A v₀ c pr.a = pr.p.toBool) → cellVal A v₀ c a = p.toBool) :
    Inst.Sound A cells v₀ ⟨b, p, a, each ps⟩ :=
  sound_each fun _ hall c hc hcb =>
    h c hc hcb fun pr hpr => hall pr hpr c hc (by rw [hps pr hpr]; exact hcb)

/-- A cell below a boundary of `𝔅(Σ)` refines a cell of each of its minimal witnessed covers. -/
theorem cover_cell (hcov : Coverage A cells) {b : N} (hb : b ∈ A.bounds) {cov : List N}
    (hc : cov ∈ A.minimalCovers b) {c : N} (hcell : c ∈ cells) (hcb : A.refines c b = true) :
    ∃ c' ∈ cov, A.refines c c' = true := by
  rcases BoundaryAlgebra.mem_minimalCovers hc with rfl | hc
  · exact ⟨b, List.mem_singleton_self _, hcb⟩
  · exact hcov.cover b hb cov hc c hcell hcb

/-- What a quantifier instance contributes to the value of `∀` on cell `c`: `A(w)`, or
`δ(w) → A(w)` with a constraint. -/
def instAll (A : BoundaryAlgebra N) (v₀ : N → Item N → Bool) (c : N)
    (w : Item N × Option (Item N)) : Bool :=
  match w.2 with
  | none => cellVal A v₀ c w.1
  | some dw => !cellVal A v₀ c dw || cellVal A v₀ c w.1

/-- What a quantifier instance contributes to the value of `∃` on cell `c`: `A(w)`, or
`δ(w) ∧ A(w)` with a constraint. -/
def instEx (A : BoundaryAlgebra N) (v₀ : N → Item N → Bool) (c : N)
    (w : Item N × Option (Item N)) : Bool :=
  match w.2 with
  | none => cellVal A v₀ c w.1
  | some dw => cellVal A v₀ c dw && cellVal A v₀ c w.1

omit [DecidableEq N] in
/-- The quantifier rules are sound for a quantifier whose value on every cell below `b` is the
minimum (`∀`) or the maximum (`∃`) over its instances. -/
theorem quantInsts_sound {b : N} {a : Item N} {k : QKind} {closed : Bool}
    {ws : List (Item N × Option (Item N))}
    (hval : ∀ c ∈ cells, A.refines c b = true →
      cellVal A v₀ c a = match k with
        | .all => ws.all (instAll A v₀ c)
        | .ex => ws.any (instEx A v₀ c))
    {i : Inst N} (hi : i ∈ quantInsts b a k closed ws) : Inst.Sound A cells v₀ i := by
  -- The premises of the single-premise instances lie on `b`.
  have hsame : ∀ (w : Item N × Option (Item N)) (pr0 : Prem N), pr0.b = b →
      ∀ pr ∈ pr0 :: (match w.2 with
        | some dw => [L b .pos dw]
        | none => ([] : List (Prem N))), pr.b = b := by
    intro w pr0 h0 pr hpr
    rcases List.mem_cons.mp hpr with rfl | hpr
    · exact h0
    · rcases w with ⟨_, _ | dw⟩
      · exact absurd hpr List.not_mem_nil
      · rw [List.mem_singleton.mp hpr]
        rfl
  cases k <;> cases closed <;> simp only [quantInsts, Bool.cond_true, Bool.cond_false] at hi
  all_goals rcases List.mem_append.mp hi with hi | hi
  -- `∀`: elimination and counterexample.
  case all.false.inl | all.true.inl =>
    obtain ⟨w, hw, hi⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp hi with rfl | hi
    · refine sound_each_same (hsame w _ rfl) fun c hc hcb hv => ?_
      have ha : cellVal A v₀ c a = true := hv _ (List.mem_cons_self ..)
      rw [hval c hc hcb] at ha
      have hw' := List.all_eq_true.mp ha w hw
      rcases w with ⟨w1, _ | dw⟩
      · exact hw'
      · have hd : cellVal A v₀ c dw = true := hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp only [instAll, hd, Bool.not_true, Bool.false_or] at hw'
        exact hw'
    · rw [List.mem_singleton.mp hi]
      refine sound_each_same (hsame w _ rfl) fun c hc hcb hv => ?_
      have h1 : cellVal A v₀ c w.1 = false := hv _ (List.mem_cons_self ..)
      rw [hval c hc hcb]
      apply Bool.eq_false_iff.mpr
      intro hall
      have hw' := List.all_eq_true.mp hall w hw
      rcases w with ⟨w1, _ | dw⟩
      · simp only [instAll] at hw'
        rw [h1] at hw'
        cases hw'
      · have hd : cellVal A v₀ c dw = true := hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp only [instAll, hd, Bool.not_true, Bool.false_or] at hw'
        rw [h1] at hw'
        cases hw'
  case all.false.inr => cases hi
  -- `∀` generic.
  case all.true.inr =>
    rw [List.mem_singleton.mp hi]
    intro _ hreq c hc hcb
    rw [hval c hc hcb]
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨alt, halt, hall⟩ := hreq _ (List.mem_map_of_mem hw)
    rcases w with ⟨w1, _ | dw⟩
    · rw [List.mem_singleton.mp halt] at hall
      exact hall _ (List.mem_singleton_self _) c hc hcb
    · rcases List.mem_cons.mp halt with rfl | halt
      · have hd : cellVal A v₀ c dw = false := hall _ (List.mem_singleton_self _) c hc hcb
        simp only [instAll, hd, Bool.not_false, Bool.true_or]
      · rw [List.mem_singleton.mp halt] at hall
        have h1 : cellVal A v₀ c w1 = true := hall _ (List.mem_cons_self ..) c hc hcb
        simp only [instAll, h1, Bool.or_true]
  -- `∃` introduction.
  case ex.false.inl | ex.true.inl =>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    refine sound_each_same (hsame w _ rfl) fun c hc hcb hv => ?_
    have h1 : cellVal A v₀ c w.1 = true := hv _ (List.mem_cons_self ..)
    rw [hval c hc hcb]
    apply List.any_eq_true.mpr
    refine ⟨w, hw, ?_⟩
    rcases w with ⟨w1, _ | dw⟩
    · exact h1
    · have hd : cellVal A v₀ c dw = true := hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      simp only [instEx, hd, Bool.true_and]
      exact h1
  case ex.false.inr => cases hi
  -- `∃` exclusion.
  case ex.true.inr =>
    rw [List.mem_singleton.mp hi]
    intro _ hreq c hc hcb
    rw [hval c hc hcb]
    apply List.any_eq_false.mpr
    intro w hw hex
    obtain ⟨alt, halt, hall⟩ := hreq _ (List.mem_map_of_mem hw)
    rcases w with ⟨w1, _ | dw⟩
    · rw [List.mem_singleton.mp halt] at hall
      have h1 : cellVal A v₀ c w1 = false := hall _ (List.mem_singleton_self _) c hc hcb
      simp only [instEx, h1] at hex
      cases hex
    · rcases List.mem_cons.mp halt with rfl | halt
      · have h1 : cellVal A v₀ c w1 = false := hall _ (List.mem_singleton_self _) c hc hcb
        simp only [instEx, h1, Bool.and_false] at hex
        cases hex
      · rw [List.mem_singleton.mp halt] at hall
        have hd : cellVal A v₀ c dw = false := hall _ (List.mem_singleton_self _) c hc hcb
        simp only [instEx, hd, Bool.false_and] at hex
        cases hex

variable [Ord N]

/-- The instances of a quantifier `∀(x : D) A(x)` or `∃(x : D) A(x)`, with or without a
constraint, meet the premise of `quantInsts_sound`: the value of the quantifier is the minimum or
the maximum over `Dom(D)`. -/
theorem quant_val (hval : CellValuations A cells v₀) {c : N} (hc : c ∈ cells) (k : QKind) (d : N)
    (body : Item N) :
    cellVal A v₀ c (.quant k d body) = match k with
      | .all => ((A.handles d).map fun h => ((body.open h).canon, (none : Option (Item N)))).all
          (instAll A v₀ c)
      | .ex => ((A.handles d).map fun h => ((body.open h).canon, (none : Option (Item N)))).any
          (instEx A v₀ c) := by
  cases k <;> simp only [List.all_map, List.any_map, Function.comp_def, instAll, instEx,
    cellVal_open (hval.perm c hc)] <;> rfl

theorem quantC_val (hval : CellValuations A cells v₀) {c : N} (hc : c ∈ cells) (k : QKind) (d : N)
    (body δ : Item N) :
    cellVal A v₀ c (.quantC k d body δ) = match k with
      | .all => ((A.handles d).map fun h => ((body.open h).canon, some (δ.open h).canon)).all
          (instAll A v₀ c)
      | .ex => ((A.handles d).map fun h => ((body.open h).canon, some (δ.open h).canon)).any
          (instEx A v₀ c) := by
  cases k <;> simp only [List.all_map, List.any_map, Function.comp_def, instAll, instEx,
    cellVal_open (hval.perm c hc)] <;> rfl

variable {σ : State N} {U : List (Item N)}

/-- The rules keyed by the shape of an item are sound. -/
theorem shapeInsts_sound (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) {a : Item N} {i : Inst N}
    (hi : i ∈ shapeInsts σ U a) : Inst.Sound σ.alg cells v₀ i := by
  cases a with
  | flip x =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, p, _, rfl | rfl⟩ := hi
    · refine sound_each_same (by simp [R]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c x = p.toBool := hv _ (List.mem_singleton_self _)
      rw [cellVal_flip, h1, Pol.toBool_opp]
    · refine sound_each_same (by simp [R]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c (.flip x) = p.toBool := hv _ (List.mem_singleton_self _)
      rw [cellVal_flip] at h1
      rw [Pol.toBool_opp, ← h1, Bool.not_not]
  | and x y =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, rfl | rfl | rfl | rfl | rfl⟩ := hi
    · refine sound_each_same (by simp [L]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c x = true := hv _ (List.mem_cons_self ..)
      have h2 : cellVal σ.alg v₀ c y = true := hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      simp only [cellVal_and, h1, h2, Pol.toBool, Bool.and_self]
    · refine sound_each_same (by simp [L]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c (.and x y) = true := hv _ (List.mem_singleton_self _)
      rw [cellVal_and, Bool.and_eq_true] at h1
      exact h1.1
    · refine sound_each_same (by simp [L]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c (.and x y) = true := hv _ (List.mem_singleton_self _)
      rw [cellVal_and, Bool.and_eq_true] at h1
      exact h1.2
    · refine sound_each_same (by simp [R]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c x = false := hv _ (List.mem_singleton_self _)
      simp only [cellVal_and, h1, Bool.false_and, Pol.toBool]
    · refine sound_each_same (by simp [R]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c y = false := hv _ (List.mem_singleton_self _)
      simp only [cellVal_and, h1, Bool.and_false, Pol.toBool]
  | or x y =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨cov, hcv, rfl⟩ := List.mem_map.mp hi
        intro hb hreq c hc hcb
        obtain ⟨c', hc', hcc'⟩ := cover_cell hcov hb hcv hc hcb
        obtain ⟨alt, halt, hall⟩ := hreq _ (List.mem_map_of_mem hc')
        rcases List.mem_cons.mp halt with rfl | halt
        · have h1 : cellVal σ.alg v₀ c x = true := hall _ (List.mem_singleton_self _) c hc hcc'
          simp only [cellVal_or, h1, Bool.true_or, Pol.toBool]
        · rw [List.mem_singleton.mp halt] at hall
          have h1 : cellVal σ.alg v₀ c y = true := hall _ (List.mem_singleton_self _) c hc hcc'
          simp only [cellVal_or, h1, Bool.or_true, Pol.toBool]
      · rw [List.mem_singleton.mp hi]
        refine sound_each_same (by simp [R]) fun c _ _ hv => ?_
        have h1 : cellVal σ.alg v₀ c x = false := hv _ (List.mem_cons_self ..)
        have h2 : cellVal σ.alg v₀ c y = false :=
          hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp only [cellVal_or, h1, h2, Bool.or_self, Pol.toBool]
    · simp only [orElimInsts] at hi
      obtain ⟨e, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      refine sound_each_same (by simp [L]) fun c _ _ hv => ?_
      have h1 : cellVal σ.alg v₀ c (.or x y) = true := hv _ (List.mem_cons_self ..)
      have h2 : cellVal σ.alg v₀ c (.imp x e) = true :=
        hv _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 : cellVal σ.alg v₀ c (.imp y e) = true :=
        hv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      rw [cellVal_or] at h1
      rw [cellVal_imp] at h2 h3
      show cellVal σ.alg v₀ c e = true
      cases hx : cellVal σ.alg v₀ c x <;> cases hy : cellVal σ.alg v₀ c y <;>
        simp_all
  | imp x e =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · simp only [cutInsts] at hi
      obtain ⟨b1, hb1, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b2, hb2, hi⟩ := List.mem_flatMap.mp hi
      split at hi
      · next m hm =>
        rw [List.mem_singleton.mp hi]
        refine sound_each fun hmB hall c hc hcm => ?_
        obtain ⟨hm1, hm2⟩ := hmeet b1 hb1 b2 hb2 m hm
        have hcB := hcov.mem c hc
        have h1 : cellVal σ.alg v₀ c x = true :=
          hall _ (List.mem_cons_self ..) c hc (htrans c hcB m hmB b1 hb1 hcm hm1)
        have h2 : cellVal σ.alg v₀ c (.imp x e) = true :=
          hall _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) c hc
            (htrans c hcB m hmB b2 hb2 hcm hm2)
        rw [cellVal_imp, h1, Bool.not_true, Bool.false_or] at h2
        exact h2
      · cases hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · refine sound_each_same (by simp [L, R]) fun c _ _ hv => ?_
        have h1 : cellVal σ.alg v₀ c e = false := hv _ (List.mem_cons_self ..)
        have h2 : cellVal σ.alg v₀ c x = true :=
          hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp only [cellVal_imp, h1, h2, Bool.not_true, Bool.or_self, Pol.toBool]
      · split at hi
        · rw [List.mem_singleton.mp hi]
          refine sound_each_same (by simp [L]) fun c _ _ hv => ?_
          have h1 : cellVal σ.alg v₀ c (.imp x .bot) = true := hv _ (List.mem_singleton_self _)
          rw [cellVal_imp, cellVal_bot, Bool.or_false, Bool.not_eq_true'] at h1
          exact h1
        · cases hi
  | quant k d body =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    exact quantInsts_sound (fun c hc _ => quant_val hval hc k d body) hi
  | quantC k d body δ =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    exact quantInsts_sound (fun c hc _ => quantC_val hval hc k d body δ) hi
  | _ => simp [shapeInsts] at hi

/-- The `≈` rules are sound: reflexivity, symmetry and transitivity by hypothesis 3, congruence by
substitutivity. -/
theorem equivInsts_sound (hval : CellValuations σ.alg cells v₀) {a : Item N} {i : Inst N}
    (hi : i ∈ equivInsts σ.alg U a) : Inst.Sound σ.alg cells v₀ i := by
  cases a with
  | equiv d l r =>
    simp only [equivInsts, List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · cases l with
      | fvar h =>
        simp only [Bool.cond_eq_ite] at hi
        split at hi
        · next hcond =>
          rw [List.mem_singleton.mp hi]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hlr, hd⟩, hh⟩ := hcond
          subst hlr
          refine sound_nil fun _ c hc hcd => ?_
          rw [cellVal_equiv]
          exact hval.refl c hc d (memB_iff.mp hd) hcd h (memB_iff.mp hh)
        · cases hi
      | bvar _ => cases hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      refine sound_each_same (by simp [L]) fun c hc _ hv => ?_
      have h1 : cellVal σ.alg v₀ c (.equiv d l r) = true := hv _ (List.mem_singleton_self _)
      rw [cellVal_equiv] at h1
      rw [cellVal_equiv]
      exact hval.symm c hc d l r h1
    · obtain ⟨w, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      refine sound_each_same (by simp [L]) fun c hc _ hv => ?_
      have h1 : cellVal σ.alg v₀ c (.equiv d l r) = true := hv _ (List.mem_cons_self ..)
      have h2 : cellVal σ.alg v₀ c (.equiv d r w) = true :=
        hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [cellVal_equiv] at h1 h2
      rw [cellVal_equiv]
      exact hval.trans c hc d l r w h1 h2
    · simp only [Bool.cond_eq_ite] at hi
      split at hi
      · cases hi
      · simp only [congruenceInsts] at hi
        obtain ⟨x, _, hi⟩ := List.mem_flatMap.mp hi
        cases x with
        | atom rel roles =>
          simp only [Bool.cond_eq_ite] at hi
          split at hi
          · next hnat =>
            obtain ⟨rs, hrs, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
            obtain ⟨hbB, hbd⟩ := List.mem_filter.mp hb
            refine sound_each_same (by simp [L]) fun c hc hcb hv => ?_
            have h1 : cellVal σ.alg v₀ c (.equiv d l r) = true := hv _ (List.mem_cons_self ..)
            have h2 : cellVal σ.alg v₀ c (.atom rel roles) = p.toBool :=
              hv _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
            rw [cellVal_equiv] at h1
            rw [cellVal_atom] at h2
            show cellVal σ.alg v₀ c (Item.atom rel rs).canon = p.toBool
            rw [cellVal_canon (hval.perm c hc), cellVal_atom,
              hval.subst c hc b hbB d hcb hbd rel hnat l r roles rs h1 hrs, h2]
          · cases hi
        | _ => cases hi
  | _ => cases hi

/-- **Soundness of the instances.** Under the hypotheses of MT-9b, every rule instance of item 14's
table is sound. -/
theorem instances_sound (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {i : Inst N} (hi : i ∈ instances σ U) : Inst.Sound σ.alg cells v₀ i := by
  unfold instances at hi
  simp only [List.mem_append, List.mem_flatMap] at hi
  rcases hi with (((((((hi | hi) | hi) | ⟨a, _, hi⟩) | hi) | ⟨a, _, hi⟩) | hi) | hi) | hi
  -- Base.
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    refine sound_nil fun _ c hc hcb => ?_
    rw [cellVal_canon (hval.perm c hc)]
    exact hagree.obs o ho c hc hcb
  -- Structural.
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      exact sound_nil fun _ _ _ _ => rfl
    · obtain ⟨k, hk, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · refine sound_nil fun _ c hc hcb => ?_
        rw [cellVal_canon (hval.perm c hc), cellVal_imp, cellVal_bot,
          hagree.coll k hk c hc hcb]
        rfl
      · rw [List.mem_singleton.mp hi]
        refine sound_nil fun _ c hc hcb => ?_
        rw [cellVal_canon (hval.perm c hc)]
        exact hagree.coll k hk c hc hcb
  -- Downward heredity.
  · obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨hb'B, hb'b⟩ := List.mem_filter.mp hb'
    simp only [Bool.cond_eq_ite] at hi
    split at hi
    · cases hi
    · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
      refine sound_each fun _ hall c hc hcb' => ?_
      exact hall _ (List.mem_singleton_self _) c hc
        (htrans c (hcov.mem c hc) b' hb'B b hb hcb' hb'b)
  -- The rules keyed by shape.
  · exact shapeInsts_sound htrans hmeet hcov hval hi
  -- Incompatibility.
  · obtain ⟨k, hk, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨hb'B, hb'b⟩ := List.mem_filter.mp hb'
    obtain ⟨hkb, hagk⟩ := hagree.incomp k hk
    have hbelow : ∀ c ∈ cells, σ.alg.refines c b' = true →
        cellVal σ.alg v₀ c k.left = false ∨ cellVal σ.alg v₀ c k.right = false :=
      fun c hc hcb' => hagk c hc (htrans c (hcov.mem c hc) b' hb'B k.b hkb hcb' hb'b)
    rcases List.mem_cons.mp hi with rfl | hi
    · refine sound_each_same (by simp [L]) fun c hc hcb' hv => ?_
      have h1 : cellVal σ.alg v₀ c k.left.canon = true := hv _ (List.mem_singleton_self _)
      rw [cellVal_canon (hval.perm c hc)] at h1
      rw [cellVal_canon (hval.perm c hc)]
      rcases hbelow c hc hcb' with h | h
      · rw [h1] at h
        cases h
      · exact h
    · rw [List.mem_singleton.mp hi]
      refine sound_each_same (by simp [L]) fun c hc hcb' hv => ?_
      have h1 : cellVal σ.alg v₀ c k.right.canon = true := hv _ (List.mem_singleton_self _)
      rw [cellVal_canon (hval.perm c hc)] at h1
      rw [cellVal_canon (hval.perm c hc)]
      rcases hbelow c hc hcb' with h | h
      · exact h
      · rw [h1] at h
        cases h
  -- The `≈` rules.
  · exact equivInsts_sound hval hi
  -- Cover-Gluing.
  · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨cov, hcv, hi⟩ := List.mem_flatMap.mp hi
    simp only [Bool.cond_eq_ite] at hi
    split at hi
    · cases hi
    · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
      intro hb hreq c hc hcb
      obtain ⟨c', hc', hcc'⟩ := cover_cell hcov hb hcv hc hcb
      obtain ⟨alt, halt, hall⟩ := hreq _ (List.mem_map_of_mem hc')
      rw [List.mem_singleton.mp halt] at hall
      exact hall _ (List.mem_singleton_self _) c hc hcc'
  -- Theorem: a recorded theorem in force agrees on every cell below its boundary.
  · obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts.mp hi
    intro _ _ c hc hcb
    show cellVal σ.alg v₀ c t.item.canon = t.p.toBool
    rw [cellVal_canon (hval.perm c hc)]
    exact hagree.thm t ht hf c hc hcb
  -- Structural, a reflection value: it agrees with every cell.
  · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    refine sound_nil fun _ c hc _ => ?_
    rw [cellVal_canon (hval.perm c hc)]
    exact hagree.refl v hv c hc

end Families

/-! ## Soundness of `Π(Σ)` -/

section Program

variable [Ord N] {σ : State N} {U : List (Item N)} {cells : List N} {v₀ : N → Item N → Bool}

/-- **Every rule is sound.** Each rule of `Π(Σ)` takes sound positive premises to a sound head. -/
theorem piOn_rule_sound (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {r : Rule (PiAtom N)} (hr : r ∈ piOn σ U) (hpos : ∀ y ∈ r.pos, AtomSound σ.alg cells v₀ y) :
    AtomSound σ.alg cells v₀ r.head := by
  rcases mem_piOn.mp hr with ⟨i, hi, hr⟩ | hr | hr
  · obtain ⟨hb, _, ps, hps, hr⟩ := mem_instRules.mp hr
    have hprem : ∀ pr ∈ ps, RecSound σ.alg cells v₀ pr.b pr.p pr.a := by
      intro pr hpr
      rcases hr with rfl | rfl
      · have h := hpos pr.recAtom (List.mem_map_of_mem hpr)
        rcases Prem.recAtom_cases pr with he | he <;> rw [he] at h <;> exact h
      · exact hpos pr.liveAtom (List.mem_map_of_mem hpr)
    have hreq : ∀ alts ∈ i.reqs, ∃ alt ∈ alts, ∀ pr ∈ alt, RecSound σ.alg cells v₀ pr.b pr.p pr.a := by
      intro alts halts
      obtain ⟨alt, halt, hsub⟩ :=
        choices_sub hps _ (List.mem_map_of_mem (f := fun alts => alts.filter fun alt =>
          alt.all (Prem.inRange σ.alg.bounds U)) halts)
      exact ⟨alt, (List.mem_filter.mp halt).1, fun pr hpr => hprem pr (hsub pr hpr)⟩
    have h := instances_sound htrans hmeet hcov hval hagree hi hb hreq
    rcases hr with rfl | rfl <;> exact h
  · obtain ⟨b, hb, a, _, rfl⟩ := mem_collRules.mp hr
    refine ⟨hb, fun c hc hcb => ?_⟩
    have h1 : cellVal σ.alg v₀ c a = true := hpos _ (List.mem_cons_self ..) c hc hcb
    have h2 : cellVal σ.alg v₀ c a = false :=
      hpos _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) c hc hcb
    rw [h1] at h2
    cases h2
  · obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr
    trivial

/-- **Every derivable atom is sound**, in every reduct of a program whose rules are rules of
`Π(Σ)`. -/
theorem derivable_sound_of_sub (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {P : Program (PiAtom N)} (hP : ∀ r ∈ P, r ∈ piOn σ U)
    {K : List (PiAtom N)} {x : PiAtom N} (h : Derivable P K x) :
    AtomSound σ.alg cells v₀ x :=
  Derivable.least (fun _ hr _ hpos => piOn_rule_sound htrans hmeet hcov hval hagree (hP _ hr) hpos) h

/-- **Every derivable atom is sound**, in every reduct of `Π(Σ)`. -/
theorem piOn_derivable_sound (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {K : List (PiAtom N)} {x : PiAtom N} (h : Derivable (piOn σ U) K x) :
    AtomSound σ.alg cells v₀ x :=
  derivable_sound_of_sub htrans hmeet hcov hval hagree (fun _ h => h) h

/-- MT-9b (a) for a program whose rules are rules of `Π(Σ)`. -/
theorem mt9b_soundness_of_sub (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {P : Program (PiAtom N)} (hP : ∀ r ∈ P, r ∈ piOn σ U)
    {M : Interp (PiAtom N)} (hM : IsWFM P M) {x : PiAtom N} (h : ¬ M.fls x) :
    AtomSound σ.alg cells v₀ x :=
  derivable_sound_of_sub htrans hmeet hcov hval hagree hP (hM.derivable_of_not_fls h)

/-- **MT-9b (a), Soundness.** An atom that is not false in the well-founded model of `Π(Σ)` is
sound; in particular, if `rec(B, p, A)` is true or undefined, every cell `c ⊑ B` has
`v^c(A) = 1` for `p = +` and `v^c(A) = 0` for `p = -`. -/
theorem piOn_mt9b_soundness (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {M : Interp (PiAtom N)} (hM : IsWFM (piOn σ U) M) {x : PiAtom N} (h : ¬ M.fls x) :
    AtomSound σ.alg cells v₀ x :=
  mt9b_soundness_of_sub htrans hmeet hcov hval hagree (fun _ h => h) hM h

/-- MT-9b (b) for a program whose rules are rules of `Π(Σ)`. -/
theorem mt9b_no_gluts_of_sub (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {P : Program (PiAtom N)} (hP : ∀ r ∈ P, r ∈ piOn σ U)
    {M : Interp (PiAtom N)} (hM : IsWFM P M) (b : N) (a : Item N) :
    M.fls (.coll b a) :=
  mt1_underivable_false hM fun hd => by
    obtain ⟨hb, hno⟩ := derivable_sound_of_sub htrans hmeet hcov hval hagree hP hd
    obtain ⟨c, hc, hcb⟩ := hcov.below b hb
    exact hno c hc hcb

/-- **MT-9b (b), No-Gluts.** Every `coll` atom is false in the well-founded model of `Π(Σ)`: a
derivation of `coll(B, A)` would make it sound, but Coverage puts a cell below `B`. -/
theorem piOn_mt9b_no_gluts (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {M : Interp (PiAtom N)} (hM : IsWFM (piOn σ U) M) (b : N) (a : Item N) :
    M.fls (.coll b a) :=
  mt9b_no_gluts_of_sub htrans hmeet hcov hval hagree (fun _ h => h) hM b a

/-- MT-1 (3) for a program whose rules are rules of `Π(Σ)`. -/
theorem mt1_collision_free_of_sub {P : Program (PiAtom N)} (hP : ∀ r ∈ P, r ∈ piOn σ U)
    {M : Interp (PiAtom N)} (hM : IsWFM P M) (hcoll : ∀ b a, M.fls (.coll b a)) :
    M.TwoValued ∧ (∀ b a, M.fls (.obs b a)) ∧ (∀ x, M.tru x ↔ x ∈ leastModel P) ∧
      (∀ x, M.fls x ↔ x ∉ leastModel P) := by
  have hobs : ∀ b a, M.fls (.obs b a) := fun b a =>
    mt1_unsupported_false hM fun _ hr hh => by
      obtain ⟨b', _, _, hpos, _⟩ := piOn_obs (hP _ hr) hh
      exact Or.inl ⟨.coll b' a, by rw [hpos]; exact List.mem_singleton_self _, hcoll b' a⟩
  have hneg : ∀ r ∈ P, ∀ x ∈ r.neg, M.fls x := fun _ hr _ hx => by
    obtain ⟨b, a, rfl⟩ := piOn_neg_obs (hP _ hr) hx
    exact hobs b a
  obtain ⟨h2, ht, hf⟩ := mt1_negated_atoms_false hM hneg
  exact ⟨h2, hobs, ht, hf⟩

/-- MT-1 (3) for `Π(Σ)` over any universe: with every `coll` atom false, the model is two-valued,
every `obs` atom is false, and its true atoms are those of the least model. -/
theorem piOn_mt1_collision_free {M : Interp (PiAtom N)} (hM : IsWFM (piOn σ U) M)
    (hcoll : ∀ b a, M.fls (.coll b a)) :
    M.TwoValued ∧ (∀ b a, M.fls (.obs b a)) ∧ (∀ x, M.tru x ↔ x ∈ leastModel (piOn σ U)) ∧
      (∀ x, M.fls x ↔ x ∉ leastModel (piOn σ U)) :=
  mt1_collision_free_of_sub (fun _ h => h) hM hcoll

/-- **MT-9b, (a) and (b), for `Π(Σ)`.** Under hypotheses 1–4 and the laws `TransOn` and `MeetBelow`
of item 4: a `rec` atom that is true or undefined is sound on every cell below its boundary; no
`(B, A)` is in `Collision`; and the well-founded model is two-valued, so (C4) holds. -/
theorem pi_mt9b {Q : List (Item N)} (htrans : σ.alg.TransOn) (hmeet : σ.alg.MeetBelow)
    (hcov : Coverage σ.alg cells) (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {M : Interp (PiAtom N)} (hM : IsWFM (pi σ Q) M) :
    (∀ b p a, ¬ M.fls (.record b p a) → RecSound σ.alg cells v₀ b p a) ∧
      (∀ b a, M.fls (.coll b a)) ∧ M.TwoValued := by
  have hP : ∀ r ∈ pi σ Q, r ∈ piOn σ (univ σ Q) := fun _ h => pi_sub h
  have hcoll := mt9b_no_gluts_of_sub htrans hmeet hcov hval hagree hP hM
  exact ⟨fun _ _ _ h => mt9b_soundness_of_sub htrans hmeet hcov hval hagree hP hM h, hcoll,
    (mt1_collision_free_of_sub hP hM hcoll).1⟩

/-! ## (c): the cell facts -/

/-- The facts of MT-9b (c): the record `(c, v^c(A), A)` for every cell `c` and every item `A` of
`U`, as base observations with the id `k`. -/
def cellFacts (A : BoundaryAlgebra N) (cells : List N) (v₀ : N → Item N → Bool)
    (U : List (Item N)) (k : Nat) : List (Observation N) :=
  cells.flatMap fun c => U.map fun a => ⟨c, Pol.ofBool (cellVal A v₀ c a), a, k⟩

/-- An id that no base observation a recorded theorem of `σ` names carries, as the kernel gives each
new observation an id of its own: the cell facts carry it, so they bring no theorem into force. -/
def State.freshId (σ : State N) : Nat :=
  ((σ.theorems.flatMap (·.bases)).map (·.id + 1)).foldr max 0

omit [DecidableEq N] [Ord N] in
theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

omit [DecidableEq N] [Ord N] in
theorem State.freshId_ne (σ : State N) : ∀ t ∈ σ.theorems, ∀ o ∈ t.bases, o.id ≠ σ.freshId := by
  intro t ht o ho he
  have h : o.id + 1 ≤ σ.freshId :=
    le_foldr_max (List.mem_map.mpr ⟨o, List.mem_flatMap.mpr ⟨t, ht, ho⟩, rfl⟩)
  rw [he] at h
  exact Nat.lt_irrefl _ h

omit [Ord N] in
/-- When no cell refines another, the cell facts agree with the valuations, so `Σ` with them
added still meets hypothesis 4, when no recorded theorem names their id. -/
theorem agrees_cellFacts {k : Nat}
    (hatom : ∀ c ∈ cells, ∀ c' ∈ cells, σ.alg.refines c' c = true → c' = c)
    (hk : ∀ t ∈ σ.theorems, ∀ o ∈ t.bases, o.id ≠ k)
    (hagree : Agrees σ cells v₀) : Agrees (σ.addObs (cellFacts σ.alg cells v₀ U k)) cells v₀ := by
  refine ⟨?_, hagree.incomp, hagree.coll, ?_, hagree.refl⟩
  · intro o ho c' hc' hc'o
    rcases List.mem_append.mp ho with ho | ho
    · exact hagree.obs o ho c' hc' hc'o
    · obtain ⟨c, hc, ho⟩ := List.mem_flatMap.mp ho
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
      have he : c' = c := hatom c hc c' hc' hc'o
      subst he
      exact (Pol.toBool_ofBool _).symm
  · -- A theorem in force with the facts added was in force before: no theorem names a fact.
    intro t ht hf c hc hcb
    refine hagree.thm t ht ?_ c hc hcb
    unfold RecordedTheorem.inForce at hf ⊢
    rw [Bool.and_eq_true] at hf ⊢
    refine ⟨List.all_eq_true.mpr fun o ho => ?_, hf.2⟩
    have hmem : o ∈ σ.observations ++ cellFacts σ.alg cells v₀ U k :=
      memB_iff.mp (List.all_eq_true.mp hf.1 o ho)
    rcases List.mem_append.mp hmem with h | h
    · exact memB_iff.mpr h
    · obtain ⟨c', _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      exact absurd rfl (hk t ht _ ho)

/-- **MT-9b (c), Closure.** Add the record `(c, v^c(A), A)` as a fact for every cell `c` and
every item `A` of `U`, each a new observation with an id no recorded theorem names. When no cell refines another and `⊑` is reflexive, (a) and (b) still hold,
and the facts decide every item of `U` on every cell: the record of `v^c(A)` is true and the
opposite record is false, for every `A ∈ U` whose canonical form lies in `U`, as every item of
`univ σ Q` does. -/
theorem piOn_mt9b_closure (hrefl : σ.alg.ReflOn) (htrans : σ.alg.TransOn)
    (hmeet : σ.alg.MeetBelow) (hcov : Coverage σ.alg cells)
    (hatom : ∀ c ∈ cells, ∀ c' ∈ cells, σ.alg.refines c' c = true → c' = c)
    (hval : CellValuations σ.alg cells v₀) (hagree : Agrees σ cells v₀)
    {M : Interp (PiAtom N)} (hM : IsWFM (piOn (σ.addObs (cellFacts σ.alg cells v₀ U σ.freshId)) U) M) :
    (∀ b p a, ¬ M.fls (.record b p a) → RecSound σ.alg cells v₀ b p a) ∧
      (∀ b a, M.fls (.coll b a)) ∧ M.TwoValued ∧
      (∀ c ∈ cells, ∀ a ∈ U, a.canon ∈ U →
        M.tru (.record c (Pol.ofBool (cellVal σ.alg v₀ c a)) a.canon) ∧
          M.fls (.record c (Pol.ofBool (cellVal σ.alg v₀ c a)).opp a.canon)) := by
  have hagree' := agrees_cellFacts (U := U) hatom σ.freshId_ne hagree
  have hsound : ∀ b p a, ¬ M.fls (.record b p a) → RecSound σ.alg cells v₀ b p a :=
    fun _ _ _ h => piOn_mt9b_soundness (σ := σ.addObs _) htrans hmeet hcov hval hagree' hM h
  have hcoll := piOn_mt9b_no_gluts (σ := σ.addObs _) htrans hmeet hcov hval hagree' hM
  refine ⟨hsound, hcoll, (piOn_mt1_collision_free hM hcoll).1, ?_⟩
  intro c hc a ha hca
  have hcB := hcov.mem c hc
  constructor
  · have hi : (⟨c, Pol.ofBool (cellVal σ.alg v₀ c a), a.canon, []⟩ : Inst N) ∈
        instances (σ.addObs (cellFacts σ.alg cells v₀ U σ.freshId)) U := by
      unfold instances
      simp only [List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))))))
      exact List.mem_map.mpr ⟨⟨c, Pol.ofBool (cellVal σ.alg v₀ c a), a, σ.freshId⟩,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨a, ha, rfl⟩⟩), rfl⟩
    exact hM.tru_of_rule (recRule_nil_mem hi hcB hca rfl) (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil)
  · apply mt1_underivable_false hM
    intro hd
    have h := piOn_derivable_sound (σ := σ.addObs _) htrans hmeet hcov hval hagree' hd c hc
      (hrefl c hcB)
    rw [cellVal_canon (hval.perm c hc), Pol.toBool_opp, Pol.toBool_ofBool] at h
    have h' : cellVal σ.alg v₀ c a = !cellVal σ.alg v₀ c a := h
    revert h'
    cases cellVal σ.alg v₀ c a <;> decide

end Program

end ULFormal.Pi
