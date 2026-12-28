import ULFormal.Pi.Item

/-!
# The boundary algebra behind an interface

`Π(Σ)` reads the boundaries of `Σ` only through the questions below ([[lean-binder-encoding]]), and the clean-room oracle reads the same facts from the boundary system rather than
re-deriving them: `𝔅(Σ)`, which includes `⊤_B` (reading-top-in-boundary-set); refinement `⊑`, reflexive (reading-obstruction-includes-self) and including
the inferred refinement below a registered meet (reading-meet-is-greatest-lower-bound); the three-valued overlap of item 4 with the
meet of a known overlap, or an ambiguous meet (reading-overlap-from-meet-status and reading-ambiguous-meet-error); `Dom(D)`, with `Dom(⊤_B)` the union of the
declared domains (reading-domain-from-boundary-system and reading-top-domain-and-closures); the native relations of a boundary (reading-congruence-relational-atoms); the witnessed covers of
item 5, whose closure and validity (reading-registered-cover-judgement, reading-cover-revision-obligation, reading-ambiguous-meet-stops-covers, reading-minimal-witnessed-covers and reading-invalid-derived-cover) stay behind the interface; and item 5's judgment of
whether a given family of cells is a witnessed cover of a boundary, which a recorded theorem's
side condition asks of the covers its derivation used (the kernel's `isWitnessedCover`); and the
kind of a handle in a boundary, which only the admission check of `RefineBoundary` reads
(`ULFormal.Pi.Refine`). The
judgment is not read from `covers`, which may hold the provider's ⊆-minimal witnessed covers only,
since a derivation may glue over a witnessed cover that is not minimal.

The interface is plain data: it states no law of item 4. The translation needs none, and the
results that will need some (MT-3, MT-4 and the like) will state them as hypotheses.
-/

namespace ULFormal.Pi

/-- The overlap of two boundaries (item 4): known, with its meet; disjoint; unknown; or a meet
that the registry leaves ambiguous (several maximal common sub-boundaries and no registered
meet). -/
inductive MeetStatus (N : Type) where
  | overlap (meet : N)
  | disjoint
  | unknown
  | ambiguous
  deriving DecidableEq, Repr

/-- What `Π(Σ)` asks of the boundary system of `Σ`. -/
structure BoundaryAlgebra (N : Type) where
  /-- `𝔅(Σ)`: the non-empty boundaries declared in `Σ`, `⊤_B` included (reading-top-in-boundary-set). -/
  bounds : List N
  /-- `⊥_B`. -/
  bot : N
  /-- Whether a name is a boundary declared in `Σ`, empty or not (reading-invalid-states-rejected). -/
  declared : N → Bool
  /-- `refines b' b` is `b' ⊑ b`; reflexive (reading-obstruction-includes-self). -/
  refines : N → N → Bool
  /-- The overlap of two boundaries (reading-overlap-from-meet-status). -/
  meet : N → N → MeetStatus N
  /-- `Dom(D)` (reading-domain-from-boundary-system and reading-top-domain-and-closures). -/
  handles : N → List N
  /-- `native d rel`: the relation `rel` is native to `d` (reading-congruence-relational-atoms). -/
  native : N → N → Bool
  /-- The witnessed covers of a boundary (item 5), each a list of cells. -/
  covers : N → List (List N)
  /-- `witnessed b cells`: the cells form a witnessed cover of `b` (item 5), in any order. -/
  witnessed : N → List N → Bool := fun _ _ => false
  /-- `contingent b h`: the handle `h` is contingent in `b` (item 6), with the contingent status
  `b` inherits from the boundaries it refines; on `⊤_B`, contingent when any declared boundary
  declares it contingent ([`audit-top-boundary-kind`]). Only `RefineBoundary`'s check reads it
  (M1(ii), M1(iii)); `Π(Σ)` does not. -/
  contingent : N → N → Bool := fun _ _ => false
  /-- The parents that a boundary was declared with. Only the admission check of `RefineBoundary`
  reads them, of refinement targets, and refuses while a target has more than one (CORE-23);
  `Π(Σ)` does not. -/
  parents : N → List N := fun _ => []

variable {N : Type} [DecidableEq N]

/-- The boundaries of `𝔅(Σ)` that refine `b`, `b` itself included when it lies in `𝔅(Σ)`. -/
def BoundaryAlgebra.subs (A : BoundaryAlgebra N) (b : N) : List N :=
  A.bounds.filter fun b' => A.refines b' b

/-- The handles of the boundaries of `𝔅(Σ)`, by which congruence rewrites replace a position
(reading-universe-congruence-rewrites). -/
def BoundaryAlgebra.allHandles (A : BoundaryAlgebra N) : List N :=
  dedupB (A.bounds.flatMap A.handles)

/-- The witnessed covers of `b` that contain no smaller witnessed cover of `b`, with the identity
cover `{b}` among the witnessed covers (reading-witnessed-covers and reading-minimal-witnessed-covers): the covers whose rule instances `Π(Σ)` holds. -/
def BoundaryAlgebra.minimalCovers (A : BoundaryAlgebra N) (b : N) : List (List N) :=
  let all := bif memB [b] (A.covers b) then A.covers b else [b] :: A.covers b
  all.filter fun cells =>
    !(all.any fun other => decide (other.length < cells.length) && subB other cells)

end ULFormal.Pi
