import ULFormal.Pi.Shape

/-!
# The facts of `Π(Σ)`

MT-1 (2) speaks of records "with no derivation from base observations, recorded theorems or
structural axioms", to which the maintainer decided on 2026-11-29 to add "or the closure of an
empty domain (`∀` generic and `∃` exclusion over a closed `D` with empty `Dom(D)`)", and the record
`2026-12-21-slot-closure` adds "or a slot closure of the universal". In `Π(Σ)` a derivation starts
from the rules with no positive premise, which `mt1_underivable_false` reads with every `not obs(…)`
literal satisfied. This file proves where those rules come from: they are the `rec` and `live` rules
of the instances of item 14's table with no requirement (`piOn_premise_free`), and those are exactly

* Base: `(B, p, A)` for `Observe±(B, A, w)`;
* Structural: `(B, -, ⊥)`, `(B, +, A → ⊥)` and `(B, -, A)` for a collapse `B ⊓ [A] = ⊥_B`,
  `(D, +, t ≈_D t)` for `t ∈ Dom(D)`, and `(B, p, R)` on every boundary for a reflection value;
* `∀` generic and `∃` exclusion over a closed domain `D ≠ ⊥_B` with `Dom(D)` empty, true or false
  vacuously, grounded by the closure, and `∀` generic over a domain `D ≠ ⊥_B` with `Dom(D)` empty
  and a slot closure of the universal, true vacuously, grounded by the slot closure;
* Theorem: `(B, p, A)` for a recorded theorem in force that names no base observation and requires
  no ground;
* `∨` by cover and Cover-Gluing over an empty witnessed cover, which item 5's Non-Vacuity rules out
  for every boundary of `𝔅(Σ)`: `piOn_premise_free_of_nonVacuous` leaves it out.

The `∀`/`∃` source is the one the added words name; `nonvacuous_premise_free` exhibits it.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type}

/-- The kind and domain of a quantifier. -/
def Item.quantOver : Item N → Option (QKind × N)
  | .quant k d _ => some (k, d)
  | .quantC k d _ _ => some (k, d)
  | _ => none

/-- The polarity of a quantifier's enumerative rule: `∀` generic grounds, `∃` exclusion excludes. -/
def QKind.enumPol : QKind → Pol
  | .all => .pos
  | .ex => .neg

/-- Every requirement of an instance has the empty alternative, so some choice of alternatives
leaves the instance with no premise. -/
def Inst.Vacuous (i : Inst N) : Prop := ∀ alts ∈ i.reqs, [] ∈ alts

theorem nil_mem_choices {α : Type} :
    ∀ {reqs : List (List (List α))}, [] ∈ choices reqs ↔ ∀ alts ∈ reqs, [] ∈ alts
  | [] => by simp [choices]
  | alts :: rest => by
    rw [choices, List.mem_flatMap]
    constructor
    · rintro ⟨alt, halt, hps⟩
      obtain ⟨ps, hps, he⟩ := List.mem_map.mp hps
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact halt
      · exact nil_mem_choices.mp hps x hx
    · intro h
      exact ⟨[], h alts (List.mem_cons_self ..),
        List.mem_map.mpr ⟨[], nil_mem_choices.mpr fun x hx => h x (List.mem_cons_of_mem _ hx), rfl⟩⟩

theorem vacuous_each {ps : List (Prem N)} (h : ∀ alts ∈ each ps, ([] : List (Prem N)) ∈ alts) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons pr rest =>
    have h1 := h [[pr]] (List.mem_cons_self ..)
    cases List.mem_singleton.mp h1

section Facts

variable [DecidableEq N] [Ord N]

/-- Where an instance with no requirement comes from, other than an empty witnessed cover. -/
inductive FactSource (σ : State N) : Inst N → Prop
  /-- Base: `Observe±(B, A, w)` in `G±`. -/
  | base {o : Observation N} : o ∈ σ.observations → FactSource σ ⟨o.b, o.p, o.item.canon, []⟩
  /-- Structural: `(B, -, ⊥)`. -/
  | bot {b : N} : b ∈ σ.alg.bounds → FactSource σ ⟨b, .neg, .bot, []⟩
  /-- Structural: `(B, +, A → ⊥)` for a collapse `B ⊓ [A] = ⊥_B`. -/
  | collapseImp {c : Collapse N} : c ∈ σ.collapses →
      FactSource σ ⟨c.b, .pos, (Item.imp c.item .bot).canon, []⟩
  /-- Structural: `(B, -, A)` for a collapse `B ⊓ [A] = ⊥_B`. -/
  | collapseNeg {c : Collapse N} : c ∈ σ.collapses → FactSource σ ⟨c.b, .neg, c.item.canon, []⟩
  /-- Structural: `(D, +, t ≈_D t)` for `t ∈ Dom(D)`. -/
  | equivRefl {d h : N} : d ∈ σ.alg.bounds → h ∈ σ.alg.handles d →
      FactSource σ ⟨d, .pos, .equiv d (.fvar h) (.fvar h), []⟩
  /-- `∀` generic over a domain `D ≠ ⊥_B` with `Dom(D)` empty that is closed or carries a slot
  closure of the universal. -/
  | vacuousAll {b d : N} {a : Item N} : a.quantOver = some (.all, d) →
      (d ∈ σ.closed ∨ σ.slotD d a = true) → d ≠ σ.alg.bot → σ.alg.handles d = [] →
      FactSource σ ⟨b, .pos, a, []⟩
  /-- `∃` exclusion over a closed domain `D ≠ ⊥_B` with `Dom(D)` empty. -/
  | vacuousEx {b d : N} {a : Item N} : a.quantOver = some (.ex, d) → d ∈ σ.closed →
      d ≠ σ.alg.bot → σ.alg.handles d = [] → FactSource σ ⟨b, .neg, a, []⟩
  /-- Theorem: a recorded theorem in force that names no base observation and requires no ground,
  such as one whose derivation discharges every assumption it makes. -/
  | thm {t : RecordedTheorem N} : t ∈ σ.theorems → t.inForce σ = true → t.prems = [] →
      FactSource σ ⟨t.b, t.p, t.item.canon, []⟩
  /-- Structural: `(B, p, R)` on a boundary `B` of `𝔅(Σ)` for a reflection value `(p, R)`. -/
  | refl {b : N} {v : Pol × Item N} : b ∈ σ.alg.bounds → v ∈ σ.reflections →
      FactSource σ ⟨b, v.1, v.2.canon, []⟩

variable {σ : State N} {U : List (Item N)}

omit [Ord N] in
theorem nil_mem_covers_of_minimal {A : BoundaryAlgebra N} {b : N} (h : [] ∈ A.minimalCovers b) :
    [] ∈ A.covers b := by
  unfold BoundaryAlgebra.minimalCovers at h
  have h := (List.mem_filter.mp h).1
  cases hb : memB [b] (A.covers b) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
  · rcases List.mem_cons.mp h with h | h
    · cases h
    · exact h
  · exact h

omit [DecidableEq N] [Ord N] in
theorem quantInsts_vacuous {b : N} {a : Item N} {k : QKind} {closed : Bool}
    {ws : List (Item N × Option (Item N))} {i : Inst N} (hi : i ∈ quantInsts b a k closed ws)
    (hv : i.Vacuous) :
    ws = [] ∧ closed = true ∧ i = ⟨b, k.enumPol, a, []⟩ := by
  cases ws with
  | nil =>
    cases k <;> cases closed <;>
      simp only [quantInsts, List.flatMap_nil, List.map_nil, List.nil_append, Bool.cond_true,
        Bool.cond_false, List.mem_singleton, List.not_mem_nil] at hi <;>
      exact ⟨rfl, rfl, hi⟩
  | cons w rest =>
    exfalso
    have hgen : ∀ (f : Item N × Option (Item N) → List (List (Prem N))),
        (∀ w, [] ∉ f w) → ∀ c : Pol, ¬ Inst.Vacuous ⟨b, c, a, (w :: rest).map f⟩ :=
      fun f hf c hw => hf w (hw _ (List.mem_cons_self ..))
    cases k <;> cases closed <;> simp only [quantInsts, Bool.cond_true, Bool.cond_false] at hi
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w1, _, hi⟩ := List.mem_flatMap.mp hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact List.cons_ne_nil _ _ (vacuous_each hv)
        · rw [List.mem_singleton.mp hi] at hv
          exact List.cons_ne_nil _ _ (vacuous_each hv)
      · cases hi
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w1, _, hi⟩ := List.mem_flatMap.mp hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact List.cons_ne_nil _ _ (vacuous_each hv)
        · rw [List.mem_singleton.mp hi] at hv
          exact List.cons_ne_nil _ _ (vacuous_each hv)
      · rw [List.mem_singleton.mp hi] at hv
        refine hgen _ (fun w h => ?_) _ hv
        rcases w with ⟨_, _ | _⟩ <;> simp at h
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w1, _, rfl⟩ := List.mem_map.mp hi
        exact List.cons_ne_nil _ _ (vacuous_each hv)
      · cases hi
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w1, _, rfl⟩ := List.mem_map.mp hi
        exact List.cons_ne_nil _ _ (vacuous_each hv)
      · rw [List.mem_singleton.mp hi] at hv
        refine hgen _ (fun w h => ?_) _ hv
        rcases w with ⟨_, _ | _⟩ <;> simp at h

omit [DecidableEq N] [Ord N] in
theorem mem_cond {α : Type} {x : α} {c : Bool} {l₁ l₂ : List α} :
    x ∈ (bif c then l₁ else l₂) ↔ (c = true ∧ x ∈ l₁) ∨ (c = false ∧ x ∈ l₂) := by
  cases c <;> simp

/-- The instance is not vacuous: one of its requirements is `each` of a nonempty list. -/
local macro "each_absurd" : tactic =>
  `(tactic| exact absurd (vacuous_each (by assumption)) (List.cons_ne_nil _ _))

theorem baseInsts_fact {i : Inst N} (hi : i ∈ baseInsts σ) : FactSource σ i := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
  exact .base ho

theorem structuralInsts_fact {i : Inst N} (hi : i ∈ structuralInsts σ) : FactSource σ i := by
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    exact .bot hb
  · obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .collapseImp hc
    · rw [List.mem_singleton.mp hi]
      exact .collapseNeg hc

omit [Ord N] in
theorem heredityInsts_not_vacuous {i : Inst N} (hi : i ∈ heredityInsts σ.alg U)
    (hv : i.Vacuous) : False := by
  obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', _, hi⟩ := List.mem_flatMap.mp hi
  rcases mem_cond.mp hi with ⟨_, hi⟩ | ⟨_, hi⟩
  · cases hi
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    each_absurd

omit [DecidableEq N] in
theorem incompInsts_not_vacuous {i : Inst N} (hi : i ∈ incompInsts σ) (hv : i.Vacuous) : False := by
  obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b', _, hi⟩ := List.mem_flatMap.mp hi
  rcases List.mem_cons.mp hi with rfl | hi
  · each_absurd
  · rw [List.mem_singleton.mp hi] at hv
    each_absurd

theorem gluingInsts_fact {i : Inst N} (hi : i ∈ gluingInsts σ.alg U) (hv : i.Vacuous) :
    FactSource σ i ∨ [] ∈ σ.alg.covers i.b := by
  obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨cells, hc, hi⟩ := List.mem_flatMap.mp hi
  rcases mem_cond.mp hi with ⟨_, hi⟩ | ⟨_, hi⟩
  · cases hi
  · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    cases cells with
    | nil => exact .inr (nil_mem_covers_of_minimal hc)
    | cons c rest =>
      have h1 := hv _ (List.mem_cons_self ..)
      simp at h1

theorem equivInsts_fact {a : Item N} {i : Inst N} (hi : i ∈ equivInsts σ.alg U a)
    (hv : i.Vacuous) : FactSource σ i := by
  cases a with
  | equiv d l r =>
    simp only [equivInsts, List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · cases l with
      | fvar h =>
        rcases mem_cond.mp hi with ⟨hc, hi⟩ | ⟨_, hi⟩
        · rw [List.mem_singleton.mp hi]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨rfl, hd⟩, hh⟩ := hc
          exact .equivRefl (memB_iff.mp hd) (memB_iff.mp hh)
        · cases hi
      | bvar _ => cases hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      each_absurd
    · obtain ⟨v, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      each_absurd
    · rcases mem_cond.mp hi with ⟨_, hi⟩ | ⟨_, hi⟩
      · cases hi
      · obtain ⟨x, _, hi⟩ := List.mem_flatMap.mp hi
        cases x with
        | atom rel roles =>
          rcases mem_cond.mp hi with ⟨_, hi⟩ | ⟨_, hi⟩
          · obtain ⟨rs, _, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
            each_absurd
          · cases hi
        | _ => cases hi
  | _ => cases hi

omit [Ord N] in
theorem orElimInsts_not_vacuous {Bs : List N} {x y : Item N} {i : Inst N}
    (hi : i ∈ orElimInsts Bs U x y) (hv : i.Vacuous) : False := by
  obtain ⟨e, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
  each_absurd

omit [DecidableEq N] [Ord N] in
theorem cutInsts_not_vacuous {A : BoundaryAlgebra N} {x c : Item N} {i : Inst N}
    (hi : i ∈ cutInsts A x c) (hv : i.Vacuous) : False := by
  obtain ⟨b1, _, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨b2, _, hi⟩ := List.mem_flatMap.mp hi
  split at hi
  · rw [List.mem_singleton.mp hi] at hv
    each_absurd
  · cases hi

theorem quant_fact {b d : N} {a : Item N} {k : QKind} {i : Inst N}
    (hq : a.quantOver = some (k, d)) {ws : List (Item N × Option (Item N))}
    (hws : ws = [] → σ.alg.handles d = [])
    (hi : i ∈ quantInsts b a k (quantGate σ k d a) ws)
    (hv : i.Vacuous) : FactSource σ i := by
  obtain ⟨hw, hc, rfl⟩ := quantInsts_vacuous hi hv
  cases k
  · simp only [quantGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hc
    exact .vacuousAll hq (hc.1.imp_left memB_iff.mp) hc.2 (hws hw)
  · simp only [quantGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact .vacuousEx hq (memB_iff.mp hc.1) hc.2 (hws hw)

theorem shapeInsts_fact {a : Item N} {i : Inst N} (hi : i ∈ shapeInsts σ U a) (hv : i.Vacuous) :
    FactSource σ i ∨ [] ∈ σ.alg.covers i.b := by
  cases a with
  | flip x =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, p, _, rfl | rfl⟩ := hi <;> each_absurd
  | and x y =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, rfl | rfl | rfl | rfl | rfl⟩ := hi <;> each_absurd
  | or x y =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨cells, hc, rfl⟩ := List.mem_map.mp hi
        cases cells with
        | nil => exact .inr (nil_mem_covers_of_minimal hc)
        | cons c rest =>
          have h1 := hv _ (List.mem_cons_self ..)
          simp at h1
      · rw [List.mem_singleton.mp hi] at hv
        each_absurd
    · exact (orElimInsts_not_vacuous hi hv).elim
  | imp x c =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · exact (cutInsts_not_vacuous hi hv).elim
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · each_absurd
      · split at hi
        · rw [List.mem_singleton.mp hi] at hv
          each_absurd
        · cases hi
  | quant k d body =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    exact .inl (quant_fact rfl List.map_eq_nil_iff.mp hi hv)
  | quantC k d body δ =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    exact .inl (quant_fact rfl List.map_eq_nil_iff.mp hi hv)
  | _ => simp [shapeInsts] at hi

theorem thmInsts_fact {i : Inst N} (hi : i ∈ thmInsts σ) (hv : i.Vacuous) : FactSource σ i := by
  obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts.mp hi
  have h0 : t.prems = [] := vacuous_each hv
  have h := FactSource.thm ht hf h0
  unfold RecordedTheorem.inst
  rw [h0]
  exact h

theorem reflInsts_fact {i : Inst N} (hi : i ∈ reflInsts σ) : FactSource σ i := by
  obtain ⟨b, hb, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
  exact .refl hb hv

/-- **The instances of item 14 with no requirement.** An instance of `Π(Σ)` over `U` some choice of
whose alternatives has no premise comes from Base, Structural (a reflection value included), `∀`
generic or `∃` exclusion over a closed domain with an empty `Dom`, `∀` generic with a slot closure
of the universal over an empty `Dom`, or a recorded theorem with no premise (`FactSource`), or else
from `∨` by cover or Cover-Gluing over an empty witnessed cover of its boundary. -/
theorem instances_fact {i : Inst N} (hi : i ∈ instances σ U) (hv : i.Vacuous) :
    FactSource σ i ∨ [] ∈ σ.alg.covers i.b := by
  unfold instances at hi
  simp only [List.mem_append, List.mem_flatMap] at hi
  rcases hi with (((((((hi | hi) | hi) | ⟨a, _, hi⟩) | hi) | ⟨a, _, hi⟩) | hi) | hi) | hi
  · exact .inl (baseInsts_fact hi)
  · exact .inl (structuralInsts_fact hi)
  · exact (heredityInsts_not_vacuous hi hv).elim
  · exact shapeInsts_fact hi hv
  · exact (incompInsts_not_vacuous hi hv).elim
  · exact .inl (equivInsts_fact hi hv)
  · exact gluingInsts_fact hi hv
  · exact .inl (thmInsts_fact hi hv)
  · exact .inl (reflInsts_fact hi)

/-- **The premise-free rules of `Π(Σ)`.** A rule of `piOn σ U` with no positive premise is the
`rec` or the `live` rule, with no premise, of an instance whose conclusion lies in `𝔅(Σ) × U` and
that `FactSource` describes, unless the instance glues or covers by an empty witnessed cover. -/
theorem piOn_premise_free {r : Rule (PiAtom N)} (h : r ∈ piOn σ U) (hp : r.pos = []) :
    ∃ i : Inst N, (FactSource σ i ∨ [] ∈ σ.alg.covers i.b) ∧ i.b ∈ σ.alg.bounds ∧ i.a ∈ U ∧
      (r = i.recRule [] ∨ r = i.liveRule []) := by
  rcases mem_piOn.mp h with ⟨i, hi, hr⟩ | hr | hr
  · obtain ⟨hb, ha, ps, hps, hr⟩ := mem_instRules.mp hr
    have hps0 : ps = [] := by
      rcases hr with rfl | rfl <;> exact List.map_eq_nil_iff.mp hp
    subst hps0
    have hv : i.Vacuous := fun alts halts =>
      (List.mem_filter.mp (nil_mem_choices.mp hps _ (List.mem_map_of_mem halts))).1
    exact ⟨i, instances_fact hi hv, hb, ha, hr⟩
  · obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr
    cases hp
  · obtain ⟨b, _, a, _, b', _, _, rfl⟩ := mem_obsRules.mp hr
    cases hp

/-- **The premise-free rules of `Π(Σ)` under item 5's Non-Vacuity**, by which no boundary of `𝔅(Σ)`
has the empty cover: each is the `rec` or the `live` rule of an instance from Base, Structural (a
reflection value included), Theorem (a recorded theorem in force that names no base observation and
requires no ground), `∀` generic or `∃` exclusion over a closed domain with an empty `Dom`, or `∀`
generic with a slot closure of the universal over an empty `Dom`. -/
theorem piOn_premise_free_of_nonVacuous (hnv : ∀ b ∈ σ.alg.bounds, [] ∉ σ.alg.covers b)
    {r : Rule (PiAtom N)} (h : r ∈ piOn σ U) (hp : r.pos = []) :
    ∃ i : Inst N, FactSource σ i ∧ i.b ∈ σ.alg.bounds ∧ i.a ∈ U ∧
      (r = i.recRule [] ∨ r = i.liveRule []) := by
  obtain ⟨i, hs, hb, ha, hr⟩ := piOn_premise_free h hp
  exact ⟨i, hs.resolve_right (hnv _ hb), hb, ha, hr⟩

end Facts

end ULFormal.Pi
