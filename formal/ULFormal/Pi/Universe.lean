import ULFormal.Pi.State

/-!
# The universe `U(Σ, Q)`

`U(Σ, Q)` is the set of tracked and queried items closed under direct sub-items, quantifier
instances `A(w)` and `δ(w)` for `w ∈ Dom(D)`, and congruence rewrites that put a handle of a
boundary of `𝔅(Σ)` at one position of a relational atom or an `≈` item (item 14, Universe; reading-polarity-flips-in-universe and reading-direct-sub-items,
reading-universe-congruence-rewrites). A quantifier contributes its instances, not its open body, and reflections and named
references contribute nothing (reading-direct-sub-items). A polarity flip belongs to `U(Σ, Q)` exactly when it arises
this way; nothing is closed under prefixing `~`.

`univ σ Q` grows the roots by rounds, each adding every successor of every member, with as many
rounds of fuel as the roots have constructors and roles: an item at distance `d` from the roots is
present after `d` rounds, and a derivation descends through sub-items and instances, each smaller
than its parent, before it rewrites a leaf at most once per position. `universeClosed σ Q` checks
that the result is closed; where it is not, the checked evaluation reports an error rather than a
truncated universe (item 14, Role).
-/

namespace ULFormal.Pi

variable {N : Type} [DecidableEq N] [Ord N]

/-- The items one step from `a`: its direct sub-items, its instances over `Dom(D)`, or its
congruence rewrites by the handles `H`. -/
def succs (A : BoundaryAlgebra N) (H : List N) : Item N → List (Item N)
  | .flip a => [a]
  | .and a c => [a, c]
  | .or a c => [a, c]
  | .imp a c => [a, c]
  | .quant _ d body => (A.handles d).map fun h => (body.open h).canon
  | .quantC _ d body δ => (A.handles d).flatMap fun h => [(body.open h).canon, (δ.open h).canon]
  | .atom rel roles => (positionRewrites H roles).map fun rs => (Item.atom rel rs).canon
  | .equiv d l r => H.flatMap fun u => [.equiv d (.fvar u) r, .equiv d l (.fvar u)]
  | .bot => []
  | .refl _ _ _ _ _ => []
  | .ref _ => []

/-- One round: the members and, once each, every successor of a member not yet present. -/
def growU (A : BoundaryAlgebra N) (H : List N) (U : List (Item N)) : List (Item N) :=
  addNew U (U.flatMap (succs A H))

/-- The tracked items of `Σ` and the items of `Q`, each once, with atoms in canonical form. -/
def roots (σ : State N) (Q : List (Item N)) : List (Item N) :=
  dedupB ((σ.tracked ++ Q).map Item.canon)

/-- The rounds `univ` allows: one more than the constructors and roles of the roots. -/
def universeFuel (σ : State N) (Q : List (Item N)) : Nat :=
  (roots σ Q).foldl (fun n a => n + a.size) 1

/-- `U(Σ, Q)`, grown from the roots for `universeFuel` rounds or until a round adds nothing. -/
def univ (σ : State N) (Q : List (Item N)) : List (Item N) :=
  loop (growU σ.alg σ.alg.allHandles) (universeFuel σ Q) (roots σ Q)

/-- Whether `univ σ Q` is closed under one more round. -/
def universeClosed (σ : State N) (Q : List (Item N)) : Bool :=
  subB (growU σ.alg σ.alg.allHandles (univ σ Q)) (univ σ Q)

end ULFormal.Pi
