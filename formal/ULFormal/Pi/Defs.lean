import ULFormal.Pi.Item

/-!
# Recursive definition systems and their formation check

The finite recursive item or boundary definition systems `{X_i := F_i(X⃗)}` of `spec/core.md` §1
item 3 (CORE-3) and their formation check, as the kernel's `checkRecursiveDefinitionSystem` in
`src/syntax.ts` performs it.

* **Systems.** A definition `Def` has a name, a level and a body, an item of `Item N` in which
  `ref X` names a definition. A system is a list of definitions; the levels of names defined
  outside it are given as a list `ext` of pairs. Levels are natural numbers, so the kernel's
  refusals of a level outside ℕ have no counterpart here.
* **Levels.** `levelOf ext S` reads a name's level, a definition of `S` winning over an external
  level and a name that is neither having level 0; `itemLevel` is the kernel's `computeItemLevel`.
* **The walk.** `refOccs` lists every occurrence of a `ref` with the flags of its position, in the
  kernel's order: a quantifier's domain constraint before its body, an antecedent before its
  consequent, the left side before the right, and the target of a reflection, which inherits the
  flags around it. The flags are sticky: once inside an antecedent, a polarity flip or a domain
  constraint, every occurrence below carries that flag. `Flags.violation` labels an occurrence as
  the kernel does: `boundary-promotion` inside a domain constraint, else `polarity-flip` inside a
  flip, else `left-of-implies` inside an antecedent. The flag `rfl`, inside the target of a
  reflection, labels nothing: the semantics of `ULFormal.Pi.DefSem` reads it. `refls` lists every
  reflection of an item, nested ones included, as `(k, J)`.
* **The check.** `checkDefs ext S` refuses with `stratification` when a name is defined twice,
  when a reflection `Refl_k(J)` inside a definition of level `n` has `level(J) > k` or `k ≥ n`, or
  when a definition's level is below its body's; otherwise with the label of the first edge, in
  the kernel's order, that carries a label and whose target reaches its source; and admits, with
  the kernel's `minLevel`, only after its last condition (default-deny). Every refusal before the
  cycle check carries the same label in the kernel, so their order does not show.
* **The conditions.** `Admissible ext S` states them declaratively: distinct names, MT-2 (1)
  (`LevelStratified`), CORE-3's level cover (`LevelCover`) and MT-2 (2) as the kernel reads it
  (`StrictlyPositive`: no edge with a label lies on a cycle of `DepReach`), and
  `checkDefs_ok_iff` shows that the check admits exactly the systems that meet them.
-/

namespace ULFormal.Pi.Defs

open ULFormal ULFormal.Pi

variable {N : Type}

/-! ## Systems, levels and the walk -/

/-- A recursive definition `name := body` at level `level`. -/
structure Def (N : Type) where
  name : N
  level : Nat
  body : Item N
  deriving DecidableEq, Repr

/-- The four refusals of the kernel's check. -/
inductive Violation where
  | leftOfImplies
  | polarityFlip
  | boundaryPromotion
  | stratification
  deriving DecidableEq, Repr

/-- The kernel's name of a refusal. -/
def Violation.name : Violation → String
  | .leftOfImplies => "left-of-implies"
  | .polarityFlip => "polarity-flip"
  | .boundaryPromotion => "boundary-promotion"
  | .stratification => "stratification-violation"

/-- The position of an occurrence: inside an antecedent, a polarity flip, a domain constraint, or
the target of a reflection. -/
structure Flags where
  ante : Bool
  flip : Bool
  dom : Bool
  rfl : Bool
  deriving DecidableEq, Repr

/-- The position at the top of a body. -/
def Flags.root : Flags := ⟨false, false, false, false⟩

/-- The kernel's label of an occurrence at a position: a domain constraint first, then a flip, then
an antecedent. -/
def Flags.violation (f : Flags) : Option Violation :=
  if f.dom then some .boundaryPromotion
  else if f.flip then some .polarityFlip
  else if f.ante then some .leftOfImplies
  else none

/-- Every occurrence of a `ref` in an item, with the flags of its position, in the kernel's walk
order. -/
def refOccs (f : Flags) : Item N → List (N × Flags)
  | .atom _ _ => []
  | .bot => []
  | .equiv _ _ _ => []
  | .ref n => [(n, f)]
  | .flip a => refOccs { f with flip := true } a
  | .and a c => refOccs f a ++ refOccs f c
  | .or a c => refOccs f a ++ refOccs f c
  | .imp a c => refOccs { f with ante := true } a ++ refOccs f c
  | .quant _ _ b => refOccs f b
  | .quantC _ _ b δ => refOccs { f with dom := true } δ ++ refOccs f b
  | .refl _ _ _ _ t => refOccs { f with rfl := true } t

/-- Every reflection `Refl_k(J)` of an item, nested ones included, as `(k, J)`, in the kernel's
walk order. -/
def refls : Item N → List (Nat × Item N)
  | .atom _ _ => []
  | .bot => []
  | .equiv _ _ _ => []
  | .ref _ => []
  | .flip a => refls a
  | .and a c => refls a ++ refls c
  | .or a c => refls a ++ refls c
  | .imp a c => refls a ++ refls c
  | .quant _ _ b => refls b
  | .quantC _ _ b δ => refls δ ++ refls b
  | .refl k _ _ _ t => (k, t) :: refls t

/-- The level an item requires, given the levels of names (the kernel's `computeItemLevel`). -/
def itemLevel (lv : N → Nat) : Item N → Nat
  | .atom _ _ => 0
  | .bot => 0
  | .equiv _ _ _ => 0
  | .ref n => lv n
  | .flip a => itemLevel lv a
  | .and a c => max (itemLevel lv a) (itemLevel lv c)
  | .or a c => max (itemLevel lv a) (itemLevel lv c)
  | .imp a c => max (itemLevel lv a) (itemLevel lv c)
  | .quant _ _ b => itemLevel lv b
  | .quantC _ _ b δ => max (itemLevel lv b) (itemLevel lv δ)
  | .refl k _ _ _ t => max (k + 1) (itemLevel lv t + 1)

/-- The names a system defines. -/
def names (S : List (Def N)) : List N := S.map Def.name

variable [DecidableEq N]

/-- The level of an external name: its last entry in `ext`, as a `Map` built from the entries
keeps it, or 0. -/
def extLevel (ext : List (N × Nat)) (n : N) : Nat :=
  ((ext.reverse.find? fun e => decide (e.1 = n)).map Prod.snd).getD 0

/-- The level of a name: its definition's, else its external level, else 0 (the kernel's
`allLevels`, which a definition overrides). -/
def levelOf (ext : List (N × Nat)) (S : List (Def N)) (n : N) : Nat :=
  match S.find? fun d => decide (d.name = n) with
  | some d => d.level
  | none => extLevel ext n

/-- Whether a name is defined by the system. -/
def defined (S : List (Def N)) (n : N) : Bool := memB n (names S)

/-- The body of a defined name (`⊥` for a name the system does not define). -/
def bodyOf (S : List (Def N)) (n : N) : Item N :=
  match S.find? fun d => decide (d.name = n) with
  | some d => d.body
  | none => .bot

/-- No name occurs twice. -/
def nodupB : List N → Bool
  | [] => true
  | a :: l => !memB a l && nodupB l

/-- The edges of the dependency graph, in the kernel's push order: one per occurrence of a defined
name in a body, from the definition to that name, with the occurrence's label. -/
def edges (S : List (Def N)) : List (N × N × Option Violation) :=
  S.flatMap fun d =>
    ((refOccs Flags.root d.body).filter fun o => defined S o.1).map fun o =>
      (d.name, o.1, o.2.violation)

/-- One round of the reachability closure from `x`: `x` and every name an edge leads to from the
set reached so far, among the defined names. -/
def reachStep (S : List (Def N)) (x : N) (R : List N) : List N :=
  (names S).filter fun y =>
    decide (y = x) || (edges S).any fun e => decide (e.2.1 = y) && memB e.1 R

/-- The defined names reachable from `x` (the closure of `reachStep`, `x` included when it is
defined). -/
def reach (S : List (Def N)) (x : N) : List N := loop (reachStep S x) (names S).length []

/-- The label of the first edge, in order, that carries a label and whose target reaches its
source. -/
def firstCycle (S : List (Def N)) : List (N × N × Option Violation) → Option Violation
  | [] => none
  | (_, _, none) :: es => firstCycle S es
  | (x, y, some v) :: es => bif memB x (reach S y) then some v else firstCycle S es

/-- The reflections of a definition meet `level(J) ≤ k < n`, and its level covers its body's. -/
def defOk (lv : N → Nat) (d : Def N) : Bool :=
  (refls d.body).all (fun r => decide (itemLevel lv r.2 ≤ r.1) && decide (r.1 < d.level)) &&
    decide (itemLevel lv d.body ≤ d.level)

/-- The kernel's `minLevel`: the largest body level, read as the level cover reads it, with the
levels of the system's definitions and of the external names. -/
def minLevel (ext : List (N × Nat)) (S : List (Def N)) : Nat :=
  (S.map fun d => itemLevel (levelOf ext S) d.body).foldl max 0

/-- The formation check (default-deny): the kernel's `checkRecursiveDefinitionSystem` on systems
whose levels are natural numbers. -/
def checkDefs (ext : List (N × Nat)) (S : List (Def N)) : Except Violation Nat :=
  if !nodupB (names S) then .error .stratification
  else if !S.all (defOk (levelOf ext S)) then .error .stratification
  else match firstCycle S (edges S) with
    | some v => .error v
    | none => .ok (minLevel ext S)

/-! ## The conditions, declaratively -/

/-- MT-2 (1): every reflection `Refl_k(J)` inside a definition of level `n` has
`level(J) ≤ k < n`. -/
def LevelStratified (ext : List (N × Nat)) (S : List (Def N)) : Prop :=
  ∀ d ∈ S, ∀ r ∈ refls d.body, itemLevel (levelOf ext S) r.2 ≤ r.1 ∧ r.1 < d.level

/-- CORE-3's level cover: every definition's level is at least its body's, read with the levels
of the definitions it references. -/
def LevelCover (ext : List (N × Nat)) (S : List (Def N)) : Prop :=
  ∀ d ∈ S, itemLevel (levelOf ext S) d.body ≤ d.level

/-- An edge `x → y`: the defined name `y` occurs in the body of a definition of `x`. -/
def DepEdge (S : List (Def N)) (x y : N) : Prop :=
  ∃ d ∈ S, d.name = x ∧ y ∈ names S ∧ ∃ f, (y, f) ∈ refOccs Flags.root d.body

/-- A contravariant edge `x → y`: an occurrence of the defined name `y` in the body of a
definition of `x` to the left of `→`, inside a polarity flip, or inside a quantifier's domain
constraint. -/
def ContraEdge (S : List (Def N)) (x y : N) : Prop :=
  ∃ d ∈ S, d.name = x ∧ y ∈ names S ∧
    ∃ f, (y, f) ∈ refOccs Flags.root d.body ∧ f.violation ≠ none

/-- Reachability in the dependency graph, reflexive and transitive. -/
inductive DepReach (S : List (Def N)) : N → N → Prop where
  | refl (x : N) : DepReach S x x
  | step {x y z : N} : DepEdge S x y → DepReach S y z → DepReach S x z

/-- MT-2 (2), as the kernel reads it: no directed cycle traverses a contravariant edge. -/
def StrictlyPositive (S : List (Def N)) : Prop :=
  ∀ x y, ContraEdge S x y → ¬ DepReach S y x

/-- The conditions of MT-2 with CORE-3's level cover. -/
structure Admissible (ext : List (N × Nat)) (S : List (Def N)) : Prop where
  nodup : (names S).Nodup
  stratified : LevelStratified ext S
  cover : LevelCover ext S
  positive : StrictlyPositive S

/-! ## The check admits exactly the systems meeting the conditions -/

theorem nodupB_iff : ∀ {l : List N}, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | a :: l => by
      rw [List.nodup_cons, ← nodupB_iff (l := l)]
      simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨memB_false.mp h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨memB_false.mpr h1, h2⟩

theorem defined_iff {S : List (Def N)} {n : N} : defined S n = true ↔ n ∈ names S := memB_iff

theorem all_defOk_iff {ext : List (N × Nat)} {S : List (Def N)} :
    S.all (defOk (levelOf ext S)) = true ↔ LevelStratified ext S ∧ LevelCover ext S := by
  simp only [List.all_eq_true, defOk, Bool.and_eq_true, decide_eq_true_eq, LevelStratified,
    LevelCover]
  constructor
  · intro h
    exact ⟨fun d hd r hr => h d hd |>.1 r hr, fun d hd => (h d hd).2⟩
  · rintro ⟨h1, h2⟩ d hd
    exact ⟨fun r hr => h1 d hd r hr, h2 d hd⟩

theorem mem_edges {S : List (Def N)} {e : N × N × Option Violation} :
    e ∈ edges S ↔ ∃ d ∈ S, ∃ o ∈ refOccs Flags.root d.body, o.1 ∈ names S ∧
      e = (d.name, o.1, o.2.violation) := by
  simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, defined_iff]
  constructor
  · rintro ⟨d, hd, o, ⟨ho, hn⟩, rfl⟩; exact ⟨d, hd, o, ho, hn, rfl⟩
  · rintro ⟨d, hd, o, ho, hn, rfl⟩; exact ⟨d, hd, o, ⟨ho, hn⟩, rfl⟩

theorem depEdge_iff {S : List (Def N)} {x y : N} :
    DepEdge S x y ↔ ∃ e ∈ edges S, e.1 = x ∧ e.2.1 = y := by
  constructor
  · rintro ⟨d, hd, rfl, hy, f, hf⟩
    exact ⟨_, mem_edges.mpr ⟨d, hd, (y, f), hf, hy, rfl⟩, rfl, rfl⟩
  · rintro ⟨e, he, rfl, rfl⟩
    obtain ⟨d, hd, o, ho, hn, rfl⟩ := mem_edges.mp he
    exact ⟨d, hd, rfl, hn, o.2, ho⟩

theorem contraEdge_iff {S : List (Def N)} {x y : N} :
    ContraEdge S x y ↔ ∃ e ∈ edges S, e.1 = x ∧ e.2.1 = y ∧ e.2.2 ≠ none := by
  constructor
  · rintro ⟨d, hd, rfl, hy, f, hf, hv⟩
    exact ⟨_, mem_edges.mpr ⟨d, hd, (y, f), hf, hy, rfl⟩, rfl, rfl, hv⟩
  · rintro ⟨e, he, rfl, rfl, hv⟩
    obtain ⟨d, hd, o, ho, hn, rfl⟩ := mem_edges.mp he
    exact ⟨d, hd, rfl, hn, o.2, ho, hv⟩

omit [DecidableEq N] in
theorem DepReach.tail {S : List (Def N)} {x y z : N} (h : DepReach S x y) (e : DepEdge S y z) :
    DepReach S x z := by
  induction h with
  | refl _ => exact .step e (.refl _)
  | step e' _ ih => exact .step e' (ih e)

omit [DecidableEq N] in
theorem DepReach.trans {S : List (Def N)} {x y z : N} (h : DepReach S x y) (h' : DepReach S y z) :
    DepReach S x z := by
  induction h with
  | refl _ => exact h'
  | step e _ ih => exact .step e (ih h')

omit [DecidableEq N] in
theorem DepEdge.mem_names {S : List (Def N)} {x y : N} (h : DepEdge S x y) : y ∈ names S := by
  obtain ⟨_, _, _, hy, _⟩ := h; exact hy

theorem mem_reachStep {S : List (Def N)} {x y : N} {R : List N} :
    y ∈ reachStep S x R ↔ y ∈ names S ∧ (y = x ∨ ∃ z ∈ R, DepEdge S z y) := by
  simp only [reachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, memB_iff]
  constructor
  · rintro ⟨hy, h | ⟨e, he, rfl, hz⟩⟩
    · exact ⟨hy, Or.inl h⟩
    · exact ⟨hy, Or.inr ⟨e.1, hz, depEdge_iff.mpr ⟨e, he, rfl, rfl⟩⟩⟩
  · rintro ⟨hy, h | ⟨z, hz, he⟩⟩
    · exact ⟨hy, Or.inl h⟩
    · obtain ⟨e, hmem, h1, h2⟩ := depEdge_iff.mp he
      subst h1 h2
      exact ⟨hy, Or.inr ⟨e, hmem, rfl, hz⟩⟩

theorem reachStep_mono (S : List (Def N)) (x : N) :
    ∀ R R' : List N, R ⊆ R' → reachStep S x R ⊆ reachStep S x R' := by
  intro R R' h y hy
  obtain ⟨hy, h' | ⟨z, hz, he⟩⟩ := mem_reachStep.mp hy
  · exact mem_reachStep.mpr ⟨hy, Or.inl h'⟩
  · exact mem_reachStep.mpr ⟨hy, Or.inr ⟨z, h hz, he⟩⟩

theorem reachStep_sub (S : List (Def N)) (x : N) : ∀ R, reachStep S x R ⊆ names S :=
  fun _ _ hy => (mem_reachStep.mp hy).1

theorem reach_spec (S : List (Def N)) (x : N) :
    (∃ i, reach S x = chain (reachStep S x) [] i) ∧ reachStep S x (reach S x) ⊆ reach S x := by
  obtain ⟨⟨i, _, hi⟩, hc⟩ := loop_spec (reachStep S x) (names S) (reachStep_mono S x)
    (reachStep_sub S x)
  exact ⟨⟨i, hi⟩, hc⟩

theorem reach_sub (S : List (Def N)) (x : N) : reach S x ⊆ names S := by
  obtain ⟨⟨i, hi⟩, _⟩ := reach_spec S x
  rw [hi]
  cases i with
  | zero => exact List.nil_subset _
  | succ i => exact reachStep_sub S x _

theorem depReach_of_mem_chain {S : List (Def N)} {x : N} :
    ∀ i, ∀ y ∈ chain (reachStep S x) [] i, DepReach S x y
  | 0, _, h => nomatch h
  | i + 1, y, h => by
      obtain ⟨_, rfl | ⟨z, hz, he⟩⟩ := mem_reachStep.mp h
      · exact .refl _
      · exact (depReach_of_mem_chain i z hz).tail he

/-- The closure `reach` is reachability, from a defined name. -/
theorem mem_reach {S : List (Def N)} {x y : N} (hx : x ∈ names S) :
    y ∈ reach S x ↔ DepReach S x y := by
  obtain ⟨⟨i, hi⟩, hc⟩ := reach_spec S x
  constructor
  · intro h
    rw [hi] at h
    exact depReach_of_mem_chain i y h
  · intro h
    have closed : ∀ {a b}, DepReach S a b → a ∈ reach S x → b ∈ reach S x := by
      intro a b h
      induction h with
      | refl _ => exact id
      | step e _ ih => exact fun ha => ih (hc (mem_reachStep.mpr ⟨e.mem_names, Or.inr ⟨_, ha, e⟩⟩))
    exact closed h (hc (mem_reachStep.mpr ⟨hx, Or.inl rfl⟩))

theorem firstCycle_eq_none {S : List (Def N)} :
    ∀ {es : List (N × N × Option Violation)}, firstCycle S es = none ↔
      ∀ e ∈ es, e.2.2 ≠ none → e.1 ∉ reach S e.2.1
  | [] => by simp [firstCycle]
  | (x, y, none) :: es => by
      simp only [firstCycle, firstCycle_eq_none (es := es), List.mem_cons, forall_eq_or_imp]
      simp
  | (x, y, some v) :: es => by
      simp only [firstCycle, List.mem_cons, forall_eq_or_imp]
      cases h : memB x (reach S y) with
      | true => simp [memB_iff.mp h]
      | false =>
        simp only [Bool.cond_false, firstCycle_eq_none (es := es), memB_false.mp h]
        simp

theorem strictlyPositive_iff {S : List (Def N)} :
    StrictlyPositive S ↔ firstCycle S (edges S) = none := by
  rw [firstCycle_eq_none]
  constructor
  · intro h e he hv hr
    obtain ⟨d, _, o, _, hn, rfl⟩ := mem_edges.mp he
    exact h _ _ (contraEdge_iff.mpr ⟨_, he, rfl, rfl, hv⟩) ((mem_reach hn).mp hr)
  · intro h x y hc hr
    obtain ⟨e, he, rfl, rfl, hv⟩ := contraEdge_iff.mp hc
    obtain ⟨d, _, o, _, hn, rfl⟩ := mem_edges.mp he
    exact h _ he hv ((mem_reach hn).mpr hr)

/-- **The check is the conditions.** `checkDefs` admits a system exactly when it meets the
conditions of MT-2 with CORE-3's level cover. -/
theorem checkDefs_ok_iff {ext : List (N × Nat)} {S : List (Def N)} :
    (∃ m, checkDefs ext S = .ok m) ↔ Admissible ext S := by
  constructor
  · rintro ⟨m, hm⟩
    unfold checkDefs at hm
    cases h1 : nodupB (names S) <;> simp only [h1, Bool.not_true, Bool.not_false] at hm
    · simp at hm
    · cases h2 : S.all (defOk (levelOf ext S)) <;> simp only [h2, Bool.not_true] at hm
      · simp at hm
      · cases h3 : firstCycle S (edges S) with
        | some v => simp [h3] at hm
        | none =>
          obtain ⟨hs, hc⟩ := all_defOk_iff.mp h2
          exact ⟨nodupB_iff.mp h1, hs, hc, strictlyPositive_iff.mpr h3⟩
  · rintro ⟨hn, hs, hc, hp⟩
    refine ⟨minLevel ext S, ?_⟩
    unfold checkDefs
    rw [nodupB_iff.mpr hn, all_defOk_iff.mpr ⟨hs, hc⟩, strictlyPositive_iff.mp hp]
    rfl

end ULFormal.Pi.Defs
