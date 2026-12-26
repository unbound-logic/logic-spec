import ULFormal.Pi.MT4

/-!
# The laws of witnessed covers

`BoundaryAlgebra.covers` is plain data: the provider of the witnessed covers judges and closes them
(`spec/core.md` §2 item 5). They are the oracle's ⊆-minimal witnessed covers, or every witnessed
cover of the kernel where M1(i) reads them too (`ULFormal.Pi.Refine`). `Π(Σ)` reads them, with the
identity cover `{B}`, through `minimalCovers`. The laws of item 5 that MT-5 uses are
stated below over exactly what `Π(Σ)` reads, `allCovers b`: the provider's covers of `b` and the
identity cover. Like the laws of item 4 in `ULFormal.Pi.MT4`, each is stated over `𝔅(Σ)` so that a
concrete algebra can be checked to meet it by evaluation, and the theorems that use one take it as a
hypothesis.

* `MeetIn` (item 4): the meet of two boundaries of `𝔅(Σ)` known to overlap lies in `𝔅(Σ)`: it is a
  declared boundary other than `⊥_B` (reading-top-in-boundary-set and reading-overlap-from-meet-status), as `evalPi` checks (`PiError.meetOutside`).
* `MeetSelf` (item 4): a boundary of `𝔅(Σ)` overlaps itself at itself, `B ⊓ B = B`. With
  `MeetBelow` it gives the reflexivity of `⊑` on `𝔅(Σ)` (`reflOn_of_meetSelf`).
* `MeetStable` (item 5, Axiom 3, Meet-Stability): if `{Bᵢ} ▷ B`, `B' ⊑ B` and each cell is known to
  overlap `B'` or disjoint from it, the base change `{Bᵢ ⊓ B' | Bᵢ known to overlap B'}`
  (`baseChange`) is a witnessed cover of `B'`. `Π(Σ)` holds the rule instances of the ⊆-minimal
  witnessed covers only, and every witnessed cover contains a minimal one, so the law reads: some
  cover of `allCovers B'` has all its cells in the base change.
* `Valid` (item 5, Validity): every witnessed cover is valid, that is, every non-empty `B' ⊑ B` is
  known to overlap some cell. Neither invalid (some `B'` disjoint from every cell) nor unverified
  (some `B'` known to overlap no cell, with an unknown overlap with one); with `DisjointBelow` it
  gives Non-Vacuity (Axiom 5) on `𝔅(Σ)` and makes no base change empty (`baseChange_ne_nil`).
* Refinement (Axiom 1) is `CellsBelow` of `ULFormal.Pi.MT4`; Identity (Axiom 2) is built into
  `allCovers` (`identity_mem_allCovers`). Transitivity (Axiom 4) is not used by MT-5.

The base change reads the overlap of a cell with `B'` as `meet Bᵢ B'`, and Validity the overlap of
`B'` with a cell as `meet B' Bᵢ`, as the clean-room oracle does; no law makes `meet` symmetric.
-/

namespace ULFormal.Pi

open ULFormal

variable {N : Type} [DecidableEq N]

/-- The overlap is known: the pair overlaps at a meet, or is disjoint (item 4). -/
def MeetStatus.known : MeetStatus N → Bool
  | .overlap _ => true
  | .disjoint => true
  | _ => false

namespace BoundaryAlgebra

/-- The witnessed covers of `b` that `Π(Σ)` reads: those of the provider, with the identity cover
`{b}` (reading-witnessed-covers and reading-minimal-witnessed-covers). `minimalCovers b` keeps the ⊆-minimal ones (`minimalCovers_eq`). -/
def allCovers (A : BoundaryAlgebra N) (b : N) : List (List N) :=
  bif memB [b] (A.covers b) then A.covers b else [b] :: A.covers b

/-- The base change `{Bᵢ ⊓ B' | Bᵢ known to overlap B'}` of the cells `cells` to `b'`. -/
def baseChange (A : BoundaryAlgebra N) (cells : List N) (b' : N) : List N :=
  cells.filterMap fun c =>
    match A.meet c b' with
    | .overlap m => some m
    | _ => none

/-- The meet of two boundaries of `𝔅(Σ)` known to overlap lies in `𝔅(Σ)` (item 4; reading-top-in-boundary-set and reading-overlap-from-meet-status). -/
def MeetIn (A : BoundaryAlgebra N) : Prop :=
  ∀ b1 ∈ A.bounds, ∀ b2 ∈ A.bounds, ∀ m, A.meet b1 b2 = .overlap m → m ∈ A.bounds

/-- A boundary of `𝔅(Σ)` overlaps itself at itself: `B ⊓ B = B` (item 4). -/
def MeetSelf (A : BoundaryAlgebra N) : Prop :=
  ∀ b ∈ A.bounds, A.meet b b = .overlap b

/-- **Meet-Stability** (item 5, Axiom 3): the base change of a witnessed cover of a boundary of
`𝔅(Σ)` to a sub-boundary `b'` of `𝔅(Σ)` that every cell is known to overlap or is disjoint from
contains a witnessed cover of `b'`. -/
def MeetStable (A : BoundaryAlgebra N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells ∈ A.allCovers b, ∀ b' ∈ A.bounds, A.refines b' b = true →
    (∀ c ∈ cells, (A.meet c b').known = true) →
      ∃ cs ∈ A.allCovers b', ∀ c ∈ cs, c ∈ A.baseChange cells b'

/-- **Validity** (item 5): every sub-boundary in `𝔅(Σ)` of a boundary of `𝔅(Σ)` is known to overlap
some cell of each witnessed cover of it. -/
def Valid (A : BoundaryAlgebra N) : Prop :=
  ∀ b ∈ A.bounds, ∀ cells ∈ A.allCovers b, ∀ b' ∈ A.bounds, A.refines b' b = true →
    ∃ c ∈ cells, ∃ m, A.meet b' c = .overlap m

variable {A : BoundaryAlgebra N} {b : N} {cells : List N}

omit [DecidableEq N] in
/-- `B ⊓ B = B` and a known meet refining both boundaries make `⊑` reflexive on `𝔅(Σ)`. -/
theorem reflOn_of_meetSelf (hself : A.MeetSelf) (hmeet : A.MeetBelow) : A.ReflOn :=
  fun b hb => (hmeet b hb b hb b (hself b hb)).1

/-- `minimalCovers b` filters `allCovers b`. -/
theorem minimalCovers_eq (A : BoundaryAlgebra N) (b : N) :
    A.minimalCovers b = (A.allCovers b).filter fun cells =>
      !((A.allCovers b).any fun other => decide (other.length < cells.length) && subB other cells) :=
  rfl

theorem mem_allCovers : cells ∈ A.allCovers b ↔ cells = [b] ∨ cells ∈ A.covers b := by
  unfold allCovers
  cases hb : memB [b] (A.covers b) <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact List.mem_cons
  · constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact memB_iff.mp hb
      · exact h

/-- **Identity** (item 5, Axiom 2): `{b} ▷ b`. -/
theorem identity_mem_allCovers (A : BoundaryAlgebra N) (b : N) : [b] ∈ A.allCovers b :=
  mem_allCovers.mpr (Or.inl rfl)

theorem allCovers_of_minimal (h : cells ∈ A.minimalCovers b) : cells ∈ A.allCovers b := by
  rw [minimalCovers_eq] at h
  exact (List.mem_filter.mp h).1

/-- A witnessed cover that `Π(Σ)` reads is ⊆-minimal, or contains a shorter one. -/
theorem minimal_or_shorter (h : cells ∈ A.allCovers b) :
    cells ∈ A.minimalCovers b ∨
      ∃ other ∈ A.allCovers b, other.length < cells.length ∧ ∀ c ∈ other, c ∈ cells := by
  cases hany : (A.allCovers b).any
      (fun other => decide (other.length < cells.length) && subB other cells) with
  | false =>
    refine Or.inl ?_
    rw [minimalCovers_eq]
    exact List.mem_filter.mpr ⟨h, by simp only [hany, Bool.not_false]⟩
  | true =>
    obtain ⟨other, hother, hlt⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, decide_eq_true_eq] at hlt
    exact Or.inr ⟨other, hother, hlt.1, subB_iff.mp hlt.2⟩

/-- Every witnessed cover that `Π(Σ)` reads contains a ⊆-minimal one, whose rule instances `Π(Σ)`
holds. -/
theorem exists_minimal_sub (h : cells ∈ A.allCovers b) :
    ∃ cs ∈ A.minimalCovers b, ∀ c ∈ cs, c ∈ cells := by
  suffices H : ∀ n (cs0 : List N), cs0.length ≤ n → cs0 ∈ A.allCovers b →
      ∃ cs ∈ A.minimalCovers b, ∀ c ∈ cs, c ∈ cs0 from H _ cells (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro cs0 hn h0
    rcases minimal_or_shorter h0 with hmin | ⟨other, _, hlt, _⟩
    · exact ⟨cs0, hmin, fun _ hc => hc⟩
    · exact absurd (Nat.lt_of_lt_of_le hlt hn) (Nat.not_lt_zero _)
  | succ n ih =>
    intro cs0 hn h0
    rcases minimal_or_shorter h0 with hmin | ⟨other, hother, hlt, hsub⟩
    · exact ⟨cs0, hmin, fun _ hc => hc⟩
    · obtain ⟨cs, hcs, hcs0⟩ := ih other (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hn)) hother
      exact ⟨cs, hcs, fun c hc => hsub c (hcs0 c hc)⟩

omit [DecidableEq N] in
theorem mem_baseChange {b' m : N} :
    m ∈ A.baseChange cells b' ↔ ∃ c ∈ cells, A.meet c b' = .overlap m := by
  unfold baseChange
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    revert h
    cases A.meet c b' <;> intro h <;> cases h
    rfl
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [h]⟩

/-- **No base change is empty** (item 5): under `Valid`, `MeetIn`, `MeetBelow` and `DisjointBelow`,
the base change of a witnessed cover of `b` to a sub-boundary `b'` of `𝔅(Σ)` whose overlap with each
cell is known has a cell. The cells are taken in `𝔅(Σ)`, where every boundary is non-empty. -/
theorem baseChange_ne_nil (hvalid : A.Valid) (hin : A.MeetIn) (hmeet : A.MeetBelow)
    (hdisj : A.DisjointBelow) (hb : b ∈ A.bounds) (hcells : cells ∈ A.allCovers b)
    (hbounds : ∀ c ∈ cells, c ∈ A.bounds) {b' : N} (hb' : b' ∈ A.bounds)
    (hb'b : A.refines b' b = true) (hknown : ∀ c ∈ cells, (A.meet c b').known = true) :
    A.baseChange cells b' ≠ [] := by
  obtain ⟨c, hc, m, hm⟩ := hvalid b hb cells hcells b' hb' hb'b
  have hcb := hbounds c hc
  have hmB := hin b' hb' c hcb m hm
  obtain ⟨hmb', hmc⟩ := hmeet b' hb' c hcb m hm
  have hk := hknown c hc
  intro hnil
  cases hcm : A.meet c b' with
  | overlap m' =>
    have hmem : m' ∈ A.baseChange cells b' := mem_baseChange.mpr ⟨c, hc, hcm⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  | disjoint => exact hdisj c hcb b' hb' hcm m hmB hmc hmb'
  | unknown => rw [hcm] at hk; cases hk
  | ambiguous => rw [hcm] at hk; cases hk

/-! ## The laws as checks

Each law is a statement over the finite lists of `𝔅(Σ)` and the covers, so a concrete algebra meets
it when a check computes `true`. `pieval` prints every check below for the algebra of every
state it evaluates (`lawsB`), and `test/formal/lean-pi.ts` requires every compared state to meet
them, so the hypotheses of the MT-3, MT-4, MT-5 and MT-9b theorems on the laws of items 4 and 5 hold
of the oracle's boundaries and covers on those states. -/

/-- `ReflOn` read as a check over `𝔅(Σ)`. -/
def reflOnB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b => A.refines b b

/-- `TransOn` read as a check over `𝔅(Σ)`. -/
def transOnB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun a => A.bounds.all fun b => A.bounds.all fun c =>
    !(A.refines a b && A.refines b c) || A.refines a c

/-- `MeetBelow` read as a check over `𝔅(Σ)`. -/
def meetBelowB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b1 => A.bounds.all fun b2 =>
    match A.meet b1 b2 with
    | .overlap m => A.refines m b1 && A.refines m b2
    | _ => true

/-- `DisjointBelow` read as a check over `𝔅(Σ)`. -/
def disjointBelowB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b1 => A.bounds.all fun b2 =>
    match A.meet b1 b2 with
    | .disjoint => A.bounds.all fun c => !(A.refines c b1 && A.refines c b2)
    | _ => true

/-- `CellsBelow` read as a check over `𝔅(Σ)`. -/
def cellsBelowB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b => (A.covers b).all fun cells => cells.all fun c => A.refines c b

/-- `MeetIn` read as a check over `𝔅(Σ)`. -/
def meetInB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b1 => A.bounds.all fun b2 =>
    match A.meet b1 b2 with
    | .overlap m => memB m A.bounds
    | _ => true

/-- `Valid` read as a check over `𝔅(Σ)`. -/
def validB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b => (A.allCovers b).all fun cells => A.bounds.all fun b' =>
    !A.refines b' b || cells.any fun c =>
      match A.meet b' c with
      | .overlap _ => true
      | _ => false

/-- `MeetStable` read as a check over `𝔅(Σ)`. -/
def meetStableB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b => (A.allCovers b).all fun cells => A.bounds.all fun b' =>
    !A.refines b' b || !(cells.all fun c => (A.meet c b').known) ||
      (A.allCovers b').any fun cs => subB cs (A.baseChange cells b')

/-- `MeetSelf` read as a check over `𝔅(Σ)`. -/
def meetSelfB (A : BoundaryAlgebra N) : Bool :=
  A.bounds.all fun b => decide (A.meet b b = .overlap b)

/-- The checks, named as `pieval` prints them. -/
def lawsB (A : BoundaryAlgebra N) : List (String × Bool) :=
  [("reflOn", A.reflOnB), ("transOn", A.transOnB), ("meetBelow", A.meetBelowB),
    ("disjointBelow", A.disjointBelowB), ("cellsBelow", A.cellsBelowB), ("meetIn", A.meetInB),
    ("valid", A.validB), ("meetStable", A.meetStableB), ("meetSelf", A.meetSelfB)]

omit [DecidableEq N] in
theorem reflOn_of_check (h : A.reflOnB = true) : A.ReflOn :=
  fun b hb => List.all_eq_true.mp h b hb

omit [DecidableEq N] in
theorem transOn_of_check (h : A.transOnB = true) : A.TransOn := by
  intro a ha b hb c hc hab hbc
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb) c hc
  simp only [hab, hbc, Bool.and_self, Bool.not_true, Bool.false_or] at h
  exact h

omit [DecidableEq N] in
theorem meetBelow_of_check (h : A.meetBelowB = true) : A.MeetBelow := by
  intro b1 hb1 b2 hb2 m hm
  have h := List.all_eq_true.mp (List.all_eq_true.mp h b1 hb1) b2 hb2
  simp only [hm, Bool.and_eq_true] at h
  exact h

omit [DecidableEq N] in
theorem disjointBelow_of_check (h : A.disjointBelowB = true) : A.DisjointBelow := by
  intro b1 hb1 b2 hb2 hd c hc h1 h2
  have h := List.all_eq_true.mp (List.all_eq_true.mp h b1 hb1) b2 hb2
  simp only [hd] at h
  have h := List.all_eq_true.mp h c hc
  simp only [h1, h2, Bool.and_self, Bool.not_true] at h
  cases h

omit [DecidableEq N] in
theorem cellsBelow_of_check (h : A.cellsBelowB = true) : A.CellsBelow :=
  fun b hb cells hcells c hc =>
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h b hb) cells hcells) c hc

theorem meetIn_of_check (h : A.meetInB = true) : A.MeetIn := by
  intro b1 hb1 b2 hb2 m hm
  have h := List.all_eq_true.mp (List.all_eq_true.mp h b1 hb1) b2 hb2
  simp only [hm] at h
  exact memB_iff.mp h

theorem valid_of_check (h : A.validB = true) : A.Valid := by
  intro b hb cells hcells b' hb' hr
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h b hb) cells hcells) b' hb'
  simp only [hr, Bool.not_true, Bool.false_or] at h
  obtain ⟨c, hc, hov⟩ := List.any_eq_true.mp h
  refine ⟨c, hc, ?_⟩
  revert hov
  cases A.meet b' c with
  | overlap m => exact fun _ => ⟨m, rfl⟩
  | disjoint => exact fun h => nomatch h
  | unknown => exact fun h => nomatch h
  | ambiguous => exact fun h => nomatch h

theorem meetStable_of_check (h : A.meetStableB = true) : A.MeetStable := by
  intro b hb cells hcells b' hb' hr hknown
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h b hb) cells hcells) b' hb'
  have hk : (cells.all fun c => (A.meet c b').known) = true := List.all_eq_true.mpr hknown
  simp only [hr, hk, Bool.not_true, Bool.false_or] at h
  obtain ⟨cs, hcs, hsub⟩ := List.any_eq_true.mp h
  exact ⟨cs, hcs, subB_iff.mp hsub⟩

theorem meetSelf_of_check (h : A.meetSelfB = true) : A.MeetSelf :=
  fun b hb => of_decide_eq_true (List.all_eq_true.mp h b hb)

end BoundaryAlgebra

end ULFormal.Pi
