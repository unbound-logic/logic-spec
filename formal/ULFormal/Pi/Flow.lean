import ULFormal.Pi.Shape

/-!
# Where the premises of `Π(Σ)` lie

Item 14's rules move records between boundaries in three ways only. Downward heredity takes a record
from a boundary to one that refines it; Scoped Cut concludes on the meet `B₁ ⊓ B₂` of the boundaries
of its premises; `∨` by cover and Cover-Gluing conclude on a boundary from records on the cells of a
witnessed cover of it. Every other rule concludes on the boundary of its premises. `Flow A bh bp`
names these four relations between the boundary `bh` of a conclusion and the boundary `bp` of a
premise, and `piOn_pos_flow` proves, for every state, that every positive premise of every rule of
`Π(Σ)` stands in one of them to the rule's head, the `obs` rules aside, whose premise `coll(B', A)`
lies on a sub-boundary `B' ⊑ B` of their head `obs(B, A)`, and the rules of the Theorem row aside,
whose premises are the leaves of a derivation and may lie on any boundary the derivation passed
through: glued over a witnessed cover and weakened onto one of its cells, a theorem has a premise on
another cell. Where those premises lie is a condition on the recorded theorems, which the proof
checker meets and `checkState` checks: each premise is reached from the theorem's boundary by the
checker's boundary moves through the covers the theorem names (`Climb`, `State.ThmChained`,
`checkState_chained`).

The relations are stated on the data of `BoundaryAlgebra`, which states no law of item 4 or 5: a
result that needs the meet to refine its pair, or the cells of a cover to refine the boundary they
cover, takes that law as a hypothesis (`ULFormal.Pi.MT4`).
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N]

/-- How the boundary `bp` of a premise stands to the boundary `bh` of the conclusion of a rule
instance: the same boundary; a boundary that `bh` refines (downward heredity); one of a pair whose
meet is `bh` (Scoped Cut); or a cell of a minimal witnessed cover of `bh` (`∨` by cover,
Cover-Gluing). -/
inductive Flow (A : BoundaryAlgebra N) (bh : N) : N → Prop
  | same : Flow A bh bh
  | down {bp : N} : A.refines bh bp = true → Flow A bh bp
  | cut {b1 b2 bp : N} : b1 ∈ A.bounds → b2 ∈ A.bounds → A.meet b1 b2 = .overlap bh →
      (bp = b1 ∨ bp = b2) → Flow A bh bp
  | cell {cells : List N} {bp : N} : cells ∈ A.minimalCovers bh → bp ∈ cells → Flow A bh bp

/-- Every premise of every alternative of every requirement of `i` flows to `i`'s conclusion. -/
def Inst.FlowsIn (A : BoundaryAlgebra N) (i : Inst N) : Prop :=
  ∀ alts ∈ i.reqs, ∀ alt ∈ alts, ∀ pr ∈ alt, Flow A i.b pr.b

section Families

variable [Ord N]

omit [Ord N] in
theorem flowsIn_nil {A : BoundaryAlgebra N} {b : N} {p : Pol} {a : Item N} :
    Inst.FlowsIn A ⟨b, p, a, []⟩ :=
  fun _ h => absurd h List.not_mem_nil

omit [Ord N] in
/-- An instance whose requirements are single premises, each flowing to its conclusion. -/
theorem flowsIn_each {A : BoundaryAlgebra N} {b : N} {p : Pol} {a : Item N} {ps : List (Prem N)}
    (h : ∀ pr ∈ ps, Flow A b pr.b) : Inst.FlowsIn A ⟨b, p, a, each ps⟩ := by
  intro alts halts alt halt pr hpr
  obtain ⟨pr', hpr', rfl⟩ := List.mem_map.mp halts
  rw [List.mem_singleton.mp halt] at hpr
  rw [List.mem_singleton.mp hpr]
  exact h pr' hpr'

omit [Ord N] in
/-- An instance whose requirements are single premises on its own boundary. -/
theorem flowsIn_each_same {A : BoundaryAlgebra N} {b : N} {p : Pol} {a : Item N}
    {ps : List (Prem N)} (h : ∀ pr ∈ ps, pr.b = b) : Inst.FlowsIn A ⟨b, p, a, each ps⟩ :=
  flowsIn_each fun pr hpr => h pr hpr ▸ Flow.same


omit [Ord N] in
/-- The quantifier rules conclude on the boundary of their premises. -/
theorem quantInsts_flowsIn {A : BoundaryAlgebra N} {b : N} {a : Item N} {k : QKind} {closed : Bool}
    {ws : List (Item N × Option (Item N))} {i : Inst N} (hi : i ∈ quantInsts b a k closed ws) :
    Inst.FlowsIn A i := by
  have hb : ∀ w : Item N × Option (Item N), ∀ pr ∈ (match w.2 with
      | some dw => [L b .pos dw]
      | none => ([] : List (Prem N))), pr.b = b := by
    intro w pr hpr
    rcases w with ⟨_, _ | dw⟩
    · exact absurd hpr List.not_mem_nil
    · rw [List.mem_singleton.mp hpr]
      rfl
  cases k <;> cases closed <;> simp only [quantInsts, Bool.cond_true, Bool.cond_false] at hi
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact flowsIn_each_same fun pr hpr => by
          rcases List.mem_cons.mp hpr with rfl | hpr
          · rfl
          · exact hb w pr hpr
      · rw [List.mem_singleton.mp hi]
        exact flowsIn_each_same fun pr hpr => by
          rcases List.mem_cons.mp hpr with rfl | hpr
          · rfl
          · exact hb w pr hpr
    · cases hi
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact flowsIn_each_same fun pr hpr => by
          rcases List.mem_cons.mp hpr with rfl | hpr
          · rfl
          · exact hb w pr hpr
      · rw [List.mem_singleton.mp hi]
        exact flowsIn_each_same fun pr hpr => by
          rcases List.mem_cons.mp hpr with rfl | hpr
          · rfl
          · exact hb w pr hpr
    · rw [List.mem_singleton.mp hi]
      intro alts halts alt halt pr hpr
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp halts
      rcases w with ⟨_, _ | dw⟩
      · rw [List.mem_singleton.mp halt] at hpr
        rw [List.mem_singleton.mp hpr]
        exact Flow.same
      · rcases List.mem_cons.mp halt with rfl | halt
        · rw [List.mem_singleton.mp hpr]
          exact Flow.same
        · rw [List.mem_singleton.mp halt] at hpr
          rcases List.mem_cons.mp hpr with rfl | hpr
          · exact Flow.same
          · rw [List.mem_singleton.mp hpr]
            exact Flow.same
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi
      exact flowsIn_each_same fun pr hpr => by
        rcases List.mem_cons.mp hpr with rfl | hpr
        · rfl
        · exact hb w pr hpr
    · cases hi
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi
      exact flowsIn_each_same fun pr hpr => by
        rcases List.mem_cons.mp hpr with rfl | hpr
        · rfl
        · exact hb w pr hpr
    · rw [List.mem_singleton.mp hi]
      intro alts halts alt halt pr hpr
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp halts
      rcases w with ⟨_, _ | dw⟩
      · rw [List.mem_singleton.mp halt] at hpr
        rw [List.mem_singleton.mp hpr]
        exact Flow.same
      · rcases List.mem_cons.mp halt with rfl | halt
        · rw [List.mem_singleton.mp hpr]
          exact Flow.same
        · rw [List.mem_singleton.mp halt] at hpr
          rw [List.mem_singleton.mp hpr]
          exact Flow.same

/-- Premises on a list of boundaries all equal to `b`. -/
local macro "same_b" : tactic =>
  `(tactic| (apply flowsIn_each_same; simp [L, R]))

theorem shapeInsts_flowsIn {σ : State N} {U : List (Item N)} {a : Item N} {i : Inst N}
    (hi : i ∈ shapeInsts σ U a) : Inst.FlowsIn σ.alg i := by
  cases a with
  | flip x =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, p, _, rfl | rfl⟩ := hi <;> same_b
  | and x y =>
    simp only [shapeInsts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨b, _, rfl | rfl | rfl | rfl | rfl⟩ := hi <;> same_b
  | or x y =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨cells, hc, rfl⟩ := List.mem_map.mp hi
        intro alts halts alt halt pr hpr
        obtain ⟨c, hcell, rfl⟩ := List.mem_map.mp halts
        rcases List.mem_cons.mp halt with rfl | halt
        · rw [List.mem_singleton.mp hpr]
          exact Flow.cell hc hcell
        · rw [List.mem_singleton.mp halt] at hpr
          rw [List.mem_singleton.mp hpr]
          exact Flow.cell hc hcell
      · rw [List.mem_singleton.mp hi]
        same_b
    · simp only [orElimInsts] at hi
      obtain ⟨e, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      same_b
  | imp x c =>
    simp only [shapeInsts, List.mem_append] at hi
    rcases hi with hi | hi
    · simp only [cutInsts] at hi
      obtain ⟨b1, hb1, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b2, hb2, hi⟩ := List.mem_flatMap.mp hi
      split at hi
      · next m hm =>
        rw [List.mem_singleton.mp hi]
        apply flowsIn_each
        intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpr
        · exact Flow.cut hb1 hb2 hm (Or.inl rfl)
        · rw [List.mem_singleton.mp hpr]
          exact Flow.cut hb1 hb2 hm (Or.inr rfl)
      · cases hi
    · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · same_b
      · split at hi
        · rw [List.mem_singleton.mp hi]
          same_b
        · cases hi
  | quant k d body =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    exact quantInsts_flowsIn hi
  | quantC k d body δ =>
    simp only [shapeInsts] at hi
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    exact quantInsts_flowsIn hi
  | _ => simp [shapeInsts] at hi

theorem equivInsts_flowsIn {A : BoundaryAlgebra N} {U : List (Item N)} {a : Item N} {i : Inst N}
    (hi : i ∈ equivInsts A U a) : Inst.FlowsIn A i := by
  cases a with
  | equiv d l r =>
    simp only [equivInsts, List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · cases l with
      | fvar h =>
        simp only [Bool.cond_eq_ite] at hi
        split at hi
        · rw [List.mem_singleton.mp hi]
          exact flowsIn_nil
        · cases hi
      | bvar _ => cases hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      same_b
    · obtain ⟨v, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      same_b
    · simp only [Bool.cond_eq_ite] at hi
      split at hi
      · cases hi
      · simp only [congruenceInsts] at hi
        obtain ⟨x, _, hi⟩ := List.mem_flatMap.mp hi
        cases x with
        | atom rel roles =>
          simp only [Bool.cond_eq_ite] at hi
          split at hi
          · obtain ⟨rs, _, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
            same_b
          · cases hi
        | _ => cases hi
  | _ => cases hi

/-- **Boundary flow of the instances.** Every premise of every instance of item 14's table lies on
the instance's own boundary, on a boundary it refines, on a member of a pair whose meet it is, or on
a cell of a minimal witnessed cover of it, unless the instance is a recorded theorem's. -/
theorem instances_flowsIn {σ : State N} {U : List (Item N)} {i : Inst N}
    (hi : i ∈ instances σ U) : Inst.FlowsIn σ.alg i ∨ i ∈ thmInsts σ := by
  unfold instances at hi
  simp only [List.mem_append, List.mem_flatMap] at hi
  rcases hi with (((((((hi | hi) | hi) | ⟨a, _, hi⟩) | hi) | ⟨a, _, hi⟩) | hi) | hi) | hi
  rotate_left 7
  · exact .inr hi
  all_goals refine .inl ?_
  · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
    exact flowsIn_nil
  · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hi
    exact flowsIn_nil
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
      exact flowsIn_nil
    · obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact flowsIn_nil
      · rw [List.mem_singleton.mp hi]
        exact flowsIn_nil
  · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b', hb', hi⟩ := List.mem_flatMap.mp hi
    simp only [Bool.cond_eq_ite] at hi
    split at hi
    · cases hi
    · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
      apply flowsIn_each
      intro pr hpr
      rw [List.mem_singleton.mp hpr]
      exact Flow.down (List.mem_filter.mp hb').2
  · exact shapeInsts_flowsIn hi
  · obtain ⟨c, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨b', _, hi⟩ := List.mem_flatMap.mp hi
    rcases List.mem_cons.mp hi with rfl | hi
    · same_b
    · rw [List.mem_singleton.mp hi]
      same_b
  · exact equivInsts_flowsIn hi
  · obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨cells, hc, hi⟩ := List.mem_flatMap.mp hi
    simp only [Bool.cond_eq_ite] at hi
    split at hi
    · cases hi
    · obtain ⟨a, _, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
      intro alts halts alt halt pr hpr
      obtain ⟨c, hcell, rfl⟩ := List.mem_map.mp halts
      rw [List.mem_singleton.mp halt] at hpr
      rw [List.mem_singleton.mp hpr]
      exact Flow.cell hc hcell

/-- A premise of the rules a recorded theorem's instance gives is one of the theorem's premises. -/
theorem thm_choice_prem {t : RecordedTheorem N} {Bs : List N} {U : List (Item N)}
    {ps : List (Prem N)} (hps : ps ∈ choices (t.inst.usable Bs U)) {pr : Prem N} (hpr : pr ∈ ps) :
    pr ∈ t.prems := by
  obtain ⟨alts, halts, alt, halt, hx⟩ := mem_choices hps pr hpr
  obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
  obtain ⟨pr0, hpr0, rfl⟩ := List.mem_map.mp halts0
  rw [List.mem_singleton.mp (List.mem_filter.mp halt).1] at hx
  rw [List.mem_singleton.mp hx]
  exact hpr0

/-- **Boundary flow of `Π(Σ)`.** Every positive premise `y` of a rule of `piOn σ U` stands in
`Flow` to the rule's head, unless the rule is `obs(B, A) ← coll(B', A)`, whose premise lies on a
sub-boundary `B' ⊑ B` of `𝔅(Σ)`, or a rule of a recorded theorem in force, whose head lies on the
theorem's boundary and whose premise is one of the theorem's premises. -/
theorem piOn_pos_flow {σ : State N} {U : List (Item N)} {r : Rule (PiAtom N)} (hr : r ∈ piOn σ U)
    {y : PiAtom N} (hy : y ∈ r.pos) :
    Flow σ.alg r.head.bnd y.bnd ∨
      (∃ b a, r.head = .obs b a ∧ y.bnd ∈ σ.alg.bounds ∧ σ.alg.refines y.bnd b = true) ∨
      ∃ t ∈ σ.theorems, t.inForce σ = true ∧ r.head.bnd = t.b ∧ ∃ pr ∈ t.prems, y.bnd = pr.b := by
  rcases mem_piOn.mp hr with ⟨i, hi, hr⟩ | hr | hr
  · obtain ⟨_, _, ps, hps, hr⟩ := mem_instRules.mp hr
    have hbnd : r.head.bnd = i.b ∧ ∃ pr ∈ ps, y.bnd = pr.b := by
      rcases hr with rfl | rfl
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        exact ⟨rfl, pr, hpr, by rw [Prem.recAtom_bnd]⟩
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
        exact ⟨rfl, pr, hpr, rfl⟩
    obtain ⟨hh, pr, hpr, hyb⟩ := hbnd
    rcases instances_flowsIn hi with hfl | hthm
    · left
      rw [hh, hyb]
      obtain ⟨alts, halts, alt, halt, hx⟩ := mem_choices hps pr hpr
      obtain ⟨alts0, halts0, rfl⟩ := List.mem_map.mp halts
      exact hfl alts0 halts0 alt (List.mem_filter.mp halt).1 pr hx
    · right; right
      obtain ⟨t, ht, hf, rfl⟩ := mem_thmInsts.mp hthm
      exact ⟨t, ht, hf, hh, pr, thm_choice_prem hps hpr, hyb⟩
  · obtain ⟨b, _, a, _, rfl⟩ := mem_collRules.mp hr
    left
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Flow.same
    · rw [List.mem_singleton.mp hy]
      exact Flow.same
  · obtain ⟨b, _, a, _, b', hb', hrb, rfl⟩ := mem_obsRules.mp hr
    right; left
    rw [List.mem_singleton.mp hy]
    exact ⟨b, a, rfl, hb', hrb⟩

end Families

/-! ## Theorem premises -/

/-- `Climb A covs c e`: the boundary moves of the proof checker, read from a conclusion on `c`
towards its premises, reach `e`: each move goes to a boundary of `𝔅(Σ)` that the current one refines,
or to a cell in `𝔅(Σ)` of a cover of the current one that `covs` names. -/
inductive Climb (A : BoundaryAlgebra N) (covs : List (N × List N)) (c : N) : N → Prop
  | refl : Climb A covs c c
  | up {d e : N} : Climb A covs c d → e ∈ A.bounds → A.refines d e = true → Climb A covs c e
  | cell {d e : N} {cells : List N} : Climb A covs c d → (d, cells) ∈ covs → e ∈ cells →
      e ∈ A.bounds → Climb A covs c e

omit [DecidableEq N] in
/-- Every boundary a climb from a boundary of `𝔅(Σ)` reaches lies in `𝔅(Σ)`. -/
theorem Climb.mem {A : BoundaryAlgebra N} {covs : List (N × List N)} {c e : N}
    (h : Climb A covs c e) (hc : c ∈ A.bounds) : e ∈ A.bounds := by
  cases h with
  | refl => exact hc
  | up _ he _ => exact he
  | cell _ _ _ he => exact he

theorem climbStep_sound {A : BoundaryAlgebra N} {covs : List (N × List N)} {c d e : N}
    (h : Climb A covs c d) (he : e ∈ climbStep A covs d) : Climb A covs c e := by
  rcases List.mem_append.mp he with he | he
  · have ⟨hb, hr⟩ := List.mem_filter.mp he
    exact .up h hb hr
  · obtain ⟨cv, hcv, he⟩ := List.mem_flatMap.mp he
    have ⟨hcv, hd⟩ := List.mem_filter.mp hcv
    have ⟨hcell, hb⟩ := List.mem_filter.mp he
    have hd : cv.1 = d := of_decide_eq_true hd
    exact .cell h (cells := cv.2) (by rw [← hd]; exact hcv) hcell (memB_iff.mp hb)

theorem climbFrom_sound {A : BoundaryAlgebra N} {covs : List (N × List N)} {c : N} :
    ∀ (n : Nat) (S : List N), (∀ s ∈ S, Climb A covs c s) →
      ∀ x ∈ climbFrom A covs n S, Climb A covs c x
  | 0, _, hS, x, hx => hS x hx
  | n + 1, S, hS, x, hx => by
    refine climbFrom_sound n _ (fun s hs => ?_) x hx
    rcases List.mem_append.mp hs with hs | hs
    · exact hS s hs
    · obtain ⟨d, hd, hsd⟩ := List.mem_flatMap.mp (List.mem_filter.mp hs).1
      exact climbStep_sound (hS d hd) hsd

/-- `RecordedTheorem.chained` is sound: each premise of a chained theorem is reached by a climb. -/
theorem RecordedTheorem.climb_of_chained {A : BoundaryAlgebra N} [Ord N] {t : RecordedTheorem N}
    (h : t.chained A = true) : ∀ pr ∈ t.prems, Climb A t.covers t.b pr.b := by
  intro pr hpr
  unfold RecordedTheorem.chained at h
  refine climbFrom_sound _ _ (fun s hs => ?_) _ (memB_iff.mp (List.all_eq_true.mp h pr hpr))
  rw [List.mem_singleton.mp hs]
  exact .refl

/-- Every premise of every recorded theorem of `σ` is reached from the theorem's boundary by the
boundary moves of the proof checker through the covers the theorem names. A derivation the checker
admits meets it (`RecordedTheorem.chained`), and `checkState` refuses a state that does not
(`checkState_chained`): it is a condition of a valid `Σ`, like the laws of the boundary algebra. -/
def State.ThmChained [Ord N] (σ : State N) : Prop :=
  ∀ t ∈ σ.theorems, ∀ pr ∈ t.prems, Climb σ.alg t.covers t.b pr.b

theorem RecordedTheorem.chained_of_check [Ord N] {A : BoundaryAlgebra N} {t : RecordedTheorem N}
    (h : t.check A = none) : t.chained A = true := by
  unfold RecordedTheorem.check at h
  cases h1 : memB t.b A.bounds <;> simp only [h1, Bool.not_false, Bool.not_true, Bool.cond_true,
    Bool.cond_false] at h
  · cases h
  cases h2 : decide (t.p = .pos) && decide (t.item = .bot) <;> simp only [h2, Bool.cond_true,
    Bool.cond_false] at h
  · cases hf : (t.covers.flatMap fun c => c.1 :: c.2).find? fun d => !memB d A.bounds <;>
      simp only [hf] at h
    · cases hc : t.chained A <;> simp only [hc, Bool.cond_true, Bool.cond_false] at h
      · cases h
      · rfl
    · cases h
  · cases h

/-- **`checkState` refuses an unchained theorem.** A state `checkState` accepts meets
`State.ThmChained`. -/
theorem checkState_chained [Ord N] {σ : State N} {Q : List (Item N)} {u : Unit}
    (h : checkState σ Q = .ok u) : σ.ThmChained := by
  unfold checkState at h
  cases hf : σ.theorems.findSome? (RecordedTheorem.check σ.alg) with
  | some e => rw [hf] at h; cases h
  | none =>
    intro t ht
    exact RecordedTheorem.climb_of_chained
      (RecordedTheorem.chained_of_check (List.findSome?_eq_none_iff.mp hf t ht))

/-- A state `evalPi` accepts meets `State.ThmChained`. -/
theorem evalPi_chained [Ord N] {σ : State N} {Q : List (Item N)} {P : Program (PiAtom N)}
    (h : evalPi σ Q = .ok P) : σ.ThmChained := by
  unfold evalPi checkPi at h
  dsimp only at h
  cases hc : checkState σ Q with
  | error e => rw [hc] at h; cases h
  | ok u => exact checkState_chained hc

/-- Every cover that the provider lists among the ⊆-minimal witnessed covers of a boundary of
`𝔅(Σ)` (`BoundaryAlgebra.covers`) is a witnessed cover by item 5's judgment
(`BoundaryAlgebra.witnessed`): a condition of a valid `Σ`, which `checkState` checks
(`checkState_coversWitnessed`). -/
def BoundaryAlgebra.CoversWitnessed (A : BoundaryAlgebra N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells ∈ A.covers b, A.witnessed b cells = true

/-- **`checkState` refuses a listed cover that is not judged witnessed.** A state `checkState`
accepts meets `BoundaryAlgebra.CoversWitnessed`. -/
theorem checkState_coversWitnessed [Ord N] {σ : State N} {Q : List (Item N)} {u : Unit}
    (h : checkState σ Q = .ok u) : σ.alg.CoversWitnessed := by
  unfold checkState at h
  cases hf : σ.theorems.findSome? (RecordedTheorem.check σ.alg) with
  | some e => rw [hf] at h; cases h
  | none =>
    rw [hf] at h
    cases hw : σ.alg.bounds.find? (fun b => !(σ.alg.covers b).all (σ.alg.witnessed b)) with
    | some b => rw [hw] at h; cases h
    | none =>
      intro b hb cells hc
      have hn := List.find?_eq_none.mp hw b hb
      have hall : (σ.alg.covers b).all (σ.alg.witnessed b) = true := by
        cases hx : (σ.alg.covers b).all (σ.alg.witnessed b) with
        | false => rw [hx] at hn; exact absurd rfl hn
        | true => rfl
      exact List.all_eq_true.mp hall cells hc

/-- A state `evalPi` accepts meets `BoundaryAlgebra.CoversWitnessed`. -/
theorem evalPi_coversWitnessed [Ord N] {σ : State N} {Q : List (Item N)} {P : Program (PiAtom N)}
    (h : evalPi σ Q = .ok P) : σ.alg.CoversWitnessed := by
  unfold evalPi checkPi at h
  dsimp only at h
  cases hc : checkState σ Q with
  | error e => rw [hc] at h; cases h
  | ok u => exact checkState_coversWitnessed hc

end ULFormal.Pi
