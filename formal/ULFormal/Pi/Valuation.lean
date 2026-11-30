import ULFormal.Pi.Item

/-!
# Classical valuations of items

MT-9b (`spec/metatheory.md`) gives each atomic cell `c` an assignment `v₀^c` of truth values to the
closed atoms and congruence items, and extends it to every item by the clauses of MT-9 (1): `⊥` is
false; `~`, `∧`, `∨` and `→` are classical; `∀(x : D) A(x)` and `∃(x : D) A(x)` take the minimum and
the maximum over `D_δ = {w ∈ Dom(D) : v(δ(w)) = 1}`, with `min ∅ = 1` and `max ∅ = 0`. `Item.val`
is that extension for an assignment `v` and a reading `dom` of `Dom(D)`.

`Item.val` evaluates an item under an environment. The environment lists the handles that the
enclosing quantifiers of a position stand for, innermost first, so the variable `bvar i` stands for
the `i`-th handle of the environment (`Term.resolve`). `v` values an atom or a congruence item once
its variables are replaced by their handles. A closed item is valued under the empty environment,
where `Term.resolve` changes nothing.

Two lemmas link `Item.val` to the way `Π(Σ)` builds items:

* `val_open`: the instance `A(w)` has the value that the body has with `w` for the quantifier's
  variable.
* `val_canon`: listing an atom's roles in canonical order changes no value when `v` does not depend
  on the order of roles.

Reflection items and named references are valued `0`. MT-9b assumes that `Σ` and `Q` name none
((C2)), so the universe of `Π(Σ)` holds none and the choice only makes `Item.val` total.
-/

namespace ULFormal.Pi

variable {N : Type}

/-- The position under the environment `env`: a variable `bvar i` becomes the `i`-th handle of
`env` when there is one; any other position is left as it is. -/
def Term.resolve (env : List N) : Term N → Term N
  | .bvar i =>
    match env[i]? with
    | some h => .fvar h
    | none => .bvar i
  | .fvar h => .fvar h

/-- The value of an item under the environment `env`, for the assignment `v` of atoms and
congruence items and the domains `dom` (MT-9 (1)). -/
def Item.val (v : Item N → Bool) (dom : N → List N) : List N → Item N → Bool
  | env, .atom rel roles => v (.atom rel (roles.map fun x => (x.1, x.2.resolve env)))
  | _, .bot => false
  | env, .equiv d l r => v (.equiv d (l.resolve env) (r.resolve env))
  | env, .flip a => !Item.val v dom env a
  | env, .and a c => Item.val v dom env a && Item.val v dom env c
  | env, .or a c => Item.val v dom env a || Item.val v dom env c
  | env, .imp a c => !Item.val v dom env a || Item.val v dom env c
  | env, .quant .all d body => (dom d).all fun h => Item.val v dom (h :: env) body
  | env, .quant .ex d body => (dom d).any fun h => Item.val v dom (h :: env) body
  | env, .quantC .all d body δ =>
    (dom d).all fun h => !Item.val v dom (h :: env) δ || Item.val v dom (h :: env) body
  | env, .quantC .ex d body δ =>
    (dom d).any fun h => Item.val v dom (h :: env) δ && Item.val v dom (h :: env) body
  | _, .refl .. => false
  | _, .ref _ => false

theorem Term.resolve_nil (t : Term N) : t.resolve [] = t := by
  cases t <;> rfl

/-- Opening the variable bound `env.length` levels out and then resolving under `env` is resolving
under `env` with the opened handle appended. -/
theorem Term.resolve_openAt (env : List N) (h : N) (t : Term N) :
    (t.openAt env.length h).resolve env = t.resolve (env ++ [h]) := by
  cases t with
  | fvar g => rfl
  | bvar i =>
    by_cases hi : i = env.length
    · subst hi
      simp [Term.openAt, Term.resolve]
    · simp only [Term.openAt, hi, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
      · simp only [Term.resolve, List.getElem?_append_left hlt]
      · have h1 : env[i]? = none := List.getElem?_eq_none (by omega)
        have h2 : (env ++ [h])[i]? = none := List.getElem?_eq_none (by simp; omega)
        simp only [Term.resolve, h1, h2]

/-- **Opening.** Putting the handle `h` where the variable bound `env.length` levels out stands,
and valuing under `env`, is valuing under `env` with `h` appended. -/
theorem Item.val_openAt (v : Item N → Bool) (dom : N → List N) (h : N) :
    ∀ (b : Item N) (env : List N),
      Item.val v dom env (b.openAt env.length h) = Item.val v dom (env ++ [h]) b := by
  intro b
  induction b with
  | atom rel roles =>
    intro env
    simp only [Item.openAt, Item.val, List.map_map, Function.comp_def, Term.resolve_openAt]
  | bot => intro env; rfl
  | equiv d l r =>
    intro env
    simp only [Item.openAt, Item.val, Term.resolve_openAt]
  | flip a ih =>
    intro env
    simp only [Item.openAt, Item.val, ih]
  | and a c iha ihc =>
    intro env
    simp only [Item.openAt, Item.val, iha, ihc]
  | or a c iha ihc =>
    intro env
    simp only [Item.openAt, Item.val, iha, ihc]
  | imp a c iha ihc =>
    intro env
    simp only [Item.openAt, Item.val, iha, ihc]
  | quant q d body ih =>
    intro env
    cases q <;> simp only [Item.openAt, Item.val] <;> congr 1 <;> funext g <;> exact ih (g :: env)
  | quantC q d body δ ihb ihδ =>
    intro env
    cases q <;> simp only [Item.openAt, Item.val] <;> congr 1 <;> funext g <;>
      rw [show env.length + 1 = (g :: env).length from rfl, ihb, ihδ] <;> rfl
  | refl lv st b j t _ => intro env; rfl
  | ref n => intro env; rfl

/-- **Instances.** The instance `A(h)` of a quantifier body, valued as a closed item, has the
value of the body with `h` for the quantifier's variable. -/
theorem Item.val_open (v : Item N → Bool) (dom : N → List N) (body : Item N) (h : N) :
    Item.val v dom [] (body.open h) = Item.val v dom [h] body :=
  Item.val_openAt v dom h body []

section Canon

variable [Ord N]

theorem insertRole_perm (x : N × Term N) :
    ∀ l : List (N × Term N), (insertRole x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertRole
    cases roleLe x y
    · exact ((insertRole_perm x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

/-- `sortRoles` lists the same roles. -/
theorem sortRoles_perm : ∀ l : List (N × Term N), (sortRoles l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertRole_perm x (sortRoles xs)).trans ((sortRoles_perm xs).cons x)

/-- **Canonical order.** When `v` does not depend on the order in which an atom lists its roles,
`Item.canon` changes no value. -/
theorem Item.val_canon {v : Item N → Bool} (dom : N → List N)
    (hv : ∀ rel rs rs', List.Perm rs rs' → v (.atom rel rs) = v (.atom rel rs')) :
    ∀ (a : Item N) (env : List N), Item.val v dom env a.canon = Item.val v dom env a := by
  intro a
  induction a with
  | atom rel roles =>
    intro env
    exact hv rel _ _ ((sortRoles_perm roles).map _)
  | bot => intro env; rfl
  | equiv d l r => intro env; rfl
  | flip a ih =>
    intro env
    simp only [Item.canon, Item.val, ih]
  | and a c iha ihc =>
    intro env
    simp only [Item.canon, Item.val, iha, ihc]
  | or a c iha ihc =>
    intro env
    simp only [Item.canon, Item.val, iha, ihc]
  | imp a c iha ihc =>
    intro env
    simp only [Item.canon, Item.val, iha, ihc]
  | quant q d body ih =>
    intro env
    cases q <;> simp only [Item.canon, Item.val, ih]
  | quantC q d body δ ihb ihδ =>
    intro env
    cases q <;> simp only [Item.canon, Item.val, ihb, ihδ]
  | refl lv st b j t _ => intro env; rfl
  | ref n => intro env; rfl

end Canon

end ULFormal.Pi
