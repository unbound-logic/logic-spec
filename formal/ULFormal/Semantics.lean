import ULFormal.Program

/-!
# The well-founded model, defined without an algorithm

This file defines the well-founded model of a finite ground normal program as Van Gelder, Ross and
Schlipf (1991) do, with no reference to how it is computed:

* a three-valued interpretation `Interp` gives each atom a truth set and a falsity set; an atom in
  neither is undefined;
* `TP P I` holds of the atoms with a rule whose body is true in `I`;
* `Unfounded P I A`: every rule for an atom of `A` has a body literal false in `I` or a positive
  body atom in `A`; `GUS P I` is the union of all unfounded sets, itself unfounded
  (`GUS_unfounded`), so the greatest;
* `W P I = ⟨TP P I, GUS P I⟩`;
* `IsWFM P M`: `M` is a fixpoint of `W P` and lies below every fixpoint in the knowledge order.

The least fixpoint is taken over all pairs of sets, consistent or not, so the definition does not
presuppose that one exists. `ULFormal.AltFixpoint` constructs it and shows that it is consistent;
`isWFM_iff_least_consistent` there shows that taking the least fixpoint among consistent
interpretations only, as Van Gelder, Ross and Schlipf do, gives the same model.
-/

namespace ULFormal

/-- A three-valued interpretation: the atoms it makes true and those it makes false. -/
structure Interp (α : Type) where
  tru : α → Prop
  fls : α → Prop

namespace Interp

variable {α : Type}

/-- The knowledge order: `J` makes true and false at least what `I` does. -/
protected def le (I J : Interp α) : Prop :=
  (∀ a, I.tru a → J.tru a) ∧ (∀ a, I.fls a → J.fls a)

instance : LE (Interp α) := ⟨Interp.le⟩

theorem le_refl (I : Interp α) : I ≤ I := ⟨fun _ h => h, fun _ h => h⟩

/-- No atom is both true and false. -/
def Consistent (I : Interp α) : Prop := ∀ a, I.tru a → I.fls a → False

/-- Every atom is true or false. -/
def TwoValued (I : Interp α) : Prop := ∀ a, I.tru a ∨ I.fls a

theorem ext {I J : Interp α} (ht : ∀ a, I.tru a ↔ J.tru a) (hf : ∀ a, I.fls a ↔ J.fls a) :
    I = J := by
  cases I with
  | mk t f =>
    cases J with
    | mk t' f' =>
      have e1 : t = t' := funext fun a => propext (ht a)
      have e2 : f = f' := funext fun a => propext (hf a)
      rw [e1, e2]

theorem le_antisymm {I J : Interp α} (h₁ : I ≤ J) (h₂ : J ≤ I) : I = J :=
  ext (fun a => ⟨h₁.1 a, h₂.1 a⟩) (fun a => ⟨h₁.2 a, h₂.2 a⟩)

end Interp

variable {α : Type}

/-- The immediate consequence operator on three-valued interpretations: the heads of the rules
whose body is true in `I` (every positive body atom true, every negative body atom false). -/
def TP (P : Program α) (I : Interp α) (a : α) : Prop :=
  ∃ r ∈ P, r.head = a ∧ (∀ b ∈ r.pos, I.tru b) ∧ (∀ b ∈ r.neg, I.fls b)

/-- `A` is an unfounded set of `P` with respect to `I` (Van Gelder, Ross and Schlipf, 1991): every
rule whose head lies in `A` has a body literal that is false in `I` (a positive atom false in `I`,
or a negative literal `not b` with `b` true in `I`) or a positive body atom in `A`. -/
def Unfounded (P : Program α) (I : Interp α) (A : α → Prop) : Prop :=
  ∀ a, A a → ∀ r ∈ P, r.head = a →
    (∃ b ∈ r.pos, I.fls b ∨ A b) ∨ (∃ b ∈ r.neg, I.tru b)

/-- The greatest unfounded set: the union of all unfounded sets. -/
def GUS (P : Program α) (I : Interp α) (a : α) : Prop :=
  ∃ A, Unfounded P I A ∧ A a

/-- The union of all unfounded sets is itself unfounded, so `GUS` is the greatest unfounded set. -/
theorem GUS_unfounded (P : Program α) (I : Interp α) : Unfounded P I (GUS P I) := by
  intro a ⟨A, hA, ha⟩ r hr hhead
  rcases hA a ha r hr hhead with ⟨b, hb, hfb | hAb⟩ | hneg
  · exact Or.inl ⟨b, hb, Or.inl hfb⟩
  · exact Or.inl ⟨b, hb, Or.inr ⟨A, hA, hAb⟩⟩
  · exact Or.inr hneg

/-- The operator `W_P` of Van Gelder, Ross and Schlipf: `T_P` for truth, the greatest unfounded set
for falsity. -/
def W (P : Program α) (I : Interp α) : Interp α := ⟨TP P I, GUS P I⟩

/-- **The well-founded model** of `P`: the least fixpoint of `W P` in the knowledge order. -/
def IsWFM (P : Program α) (M : Interp α) : Prop :=
  W P M = M ∧ ∀ J, W P J = J → M ≤ J

theorem tru_iff_of_fix {P : Program α} {J : Interp α} (h : W P J = J) (a : α) :
    J.tru a ↔ TP P J a := by
  have e : TP P J a = J.tru a := congrArg (fun I => Interp.tru I a) h
  rw [e]

theorem fls_iff_of_fix {P : Program α} {J : Interp α} (h : W P J = J) (a : α) :
    J.fls a ↔ GUS P J a := by
  have e : GUS P J a = J.fls a := congrArg (fun I => Interp.fls I a) h
  rw [e]

/-- At most one interpretation is the well-founded model. -/
theorem IsWFM.unique {P : Program α} {M M' : Interp α} (h : IsWFM P M) (h' : IsWFM P M') :
    M = M' :=
  Interp.le_antisymm (h.2 M' h'.1) (h'.2 M h.1)

end ULFormal
