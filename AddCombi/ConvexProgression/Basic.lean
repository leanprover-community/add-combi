/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Separation.Basic

import AddCombi.Mathlib.Analysis.Convex.Star
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Convex progressions

Let `K` be an ordered field, `V` a `K`-module and `M : Submodule R V` a lattice in `V`. A convex
progression in an abelian group `G` with lattice `M` is given by an `origin : G`, a homomorphism
`hom : M →+ G` and a compact `K`-convex set `body` in `V` containing `0`. Its points are the
elements `origin + hom ℓ`, where `ℓ` is a lattice point of `body`, that is an `ℓ : M` that lies in
`body`. We write `x ∈ P` when `x` is a point of `P`. It is `t`-proper, written `P.IsProper t`, when
`hom` is injective on the lattice points of `t • body`.

The lattice points of the body form a finite set when `M` is discrete. If `R` is discrete in `K`,
every `M` with `[M.IsLattice K]` is discrete, but this is not yet in Mathlib.

## Main definitions

* `ConvexProgression K M G`: a convex progression in `G` with lattice `M`, whose body is compact,
  `K`-convex and contains `0`.
* `ConvexProgression.latticePoints`: the lattice points of the body.
* `ConvexProgression.toSet`: the set of points of a convex progression.
* `ConvexProgression.points`: the finset of points of a convex progression with a discrete lattice.
* `ConvexProgression.IsProper t`: `hom` is injective on the lattice points of `t • body`.
* `c +ᵥ P`: the translate of `P`, with origin `c + P.origin`.
* `ConvexProgression.relations`: the kernel of `hom`.

## Main statements

* `ConvexProgression.finite_latticePoints`: the body has finitely many lattice points in a discrete
  lattice.
* `ConvexProgression.isProper_one_iff_ncard`: a convex progression is `1`-proper if and only if it
  has as many points as its body has lattice points.
* `ConvexProgression.mem_vadd`, `ConvexProgression.toSet_vadd` and `ConvexProgression.points_vadd`:
  the points of `c +ᵥ P` are the translates by `c` of the points of `P`.
* `ConvexProgression.isProper_iff_relations`: `P` is `t`-proper if and only if no nonzero relation
  is a difference of two lattice points of `t • body`.
* `ConvexProgression.IsProper.mono`: being `b`-proper implies being `a`-proper for all
  `0 ≤ a ≤ b`.

## References

* B. Green, *Notes on progressions and convex geometry*.
* T. Tao and V. H. Vu, *John-type theorems for generalized arithmetic progressions and iterated
  sumsets*, Advances in Mathematics 219 (2008), 428–449.
* P. van Hintum and P. Keevash, *Locality in sumsets*, Section 3.2.

## TODO

Assume `[M.IsLattice K]` instead of `[DiscreteTopology M]` once Mathlib shows that lattices are
discrete, which is https://github.com/leanprover-community/mathlib4/pull/46286.

## Tags

convex progression, lattice points, additive combinatorics
-/

public section

open Finset
open scoped Pointwise

-- TODO: Generalize `ConvexBody` to ordered fields and use it for `body`.
/-- A convex progression with lattice `M`: the set of the elements `origin + hom ℓ`, where `ℓ : M`
lies in the compact `K`-convex set `body` containing `0`. -/
structure ConvexProgression (K : Type*) {R V : Type*} [Semiring K] [PartialOrder K] [Semiring R]
    [AddCommMonoid V] [Module R V] [SMul K V] [TopologicalSpace V] (M : Submodule R V)
    (G : Type*) [AddCommGroup G] where
  /-- The base point. -/
  origin : G
  /-- The homomorphism from the lattice to `G`. -/
  hom : M →+ G
  /-- The compact convex set whose lattice points parametrize the progression. -/
  body : Set V
  /-- The body is convex. -/
  convex_body : Convex K body
  /-- The body is compact. -/
  isCompact_body : IsCompact body
  /-- The body contains `0`. -/
  zero_mem_body : 0 ∈ body

namespace ConvexProgression

section Semiring

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Semiring R] [AddCommMonoid V]
  [Module R V] [SMul K V] [TopologicalSpace V] {M : Submodule R V} [AddCommGroup G]
  {P : ConvexProgression K M G}

/-- The lattice points of the body of `P`: the `ℓ : M` that lie in `P.body`. -/
@[expose]
def latticePoints (P : ConvexProgression K M G) : Set M := {ℓ | (ℓ : V) ∈ P.body}

@[simp]
lemma mem_latticePoints {ℓ : M} : ℓ ∈ P.latticePoints ↔ (ℓ : V) ∈ P.body := .rfl

/-- An element `x` belongs to a convex progression `P` if `x = P.origin + P.hom ℓ` for some lattice
point `ℓ` of `P.body`. -/
instance : Membership G (ConvexProgression K M G) where
  mem P x := ∃ ℓ ∈ P.latticePoints, P.origin + P.hom ℓ = x

lemma mem_def {x : G} : x ∈ P ↔ ∃ ℓ ∈ P.latticePoints, P.origin + P.hom ℓ = x := .rfl

/-- The set of points of a convex progression. -/
@[expose, coe]
def toSet (P : ConvexProgression K M G) : Set G := {x | x ∈ P}

instance : CoeTC (ConvexProgression K M G) (Set G) := ⟨toSet⟩

@[simp, norm_cast]
lemma mem_toSet {x : G} : x ∈ (P : Set G) ↔ x ∈ P := .rfl

/-- The points of a convex progression are the image of the lattice points of its body. -/
lemma toSet_eq_image (P : ConvexProgression K M G) :
    (P : Set G) = (fun ℓ ↦ P.origin + P.hom ℓ) '' P.latticePoints :=
  rfl

/-- A convex progression is `t`-proper if `hom` is injective on the lattice points of
`t • body`. -/
@[expose]
def IsProper (t : K) (P : ConvexProgression K M G) : Prop :=
  Set.InjOn P.hom {ℓ : M | (ℓ : V) ∈ t • P.body}

/-- The origin is a point of a convex progression. -/
@[simp]
lemma origin_mem (P : ConvexProgression K M G) : P.origin ∈ P := ⟨0, P.zero_mem_body, by simp⟩

/-! ### Translates -/

/-- The translate `c +ᵥ P` of a convex progression adds `c` to the origin. -/
@[simps]
instance : VAdd G (ConvexProgression K M G) where
  vadd c P := { P with origin := c + P.origin }

/-- The points of `c +ᵥ P` are the translates by `c` of the points of `P`. -/
lemma mem_vadd {c x : G} : x ∈ c +ᵥ P ↔ ∃ y ∈ P, c + y = x := by
  constructor
  · rintro ⟨ℓ, hℓ, rfl⟩
    exact ⟨_, ⟨ℓ, hℓ, rfl⟩, (add_assoc ..).symm⟩
  · rintro ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨ℓ, hℓ, add_assoc ..⟩

@[simp, norm_cast]
lemma toSet_vadd (c : G) (P : ConvexProgression K M G) :
    ((c +ᵥ P : ConvexProgression K M G) : Set G) = c +ᵥ (P : Set G) := by
  ext
  simp [mem_vadd, Set.mem_vadd_set]

/-- A translate of a convex progression is `t`-proper if and only if the progression is. -/
@[simp]
lemma isProper_vadd_iff (t : K) (c : G) (P : ConvexProgression K M G) :
    (c +ᵥ P).IsProper t ↔ P.IsProper t :=
  .rfl

end Semiring

section Relations

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Ring R] [AddCommGroup V] [Module R V]
  [SMul K V] [TopologicalSpace V] {M : Submodule R V} [AddCommGroup G]

/-- The lattice of relations of a convex progression `P`: the kernel of `P.hom`. -/
@[expose]
def relations (P : ConvexProgression K M G) : AddSubgroup M := P.hom.ker

@[simp]
lemma mem_relations {P : ConvexProgression K M G} {v : M} : v ∈ P.relations ↔ P.hom v = 0 := .rfl

/-- A convex progression is `t`-proper if and only if no nonzero relation is a difference of two
lattice points of `t • body`. -/
lemma isProper_iff_relations (t : K) (P : ConvexProgression K M G) :
    P.IsProper t ↔ ∀ v ∈ P.relations,
      v ∈ {ℓ : M | (ℓ : V) ∈ t • P.body} - {ℓ : M | (ℓ : V) ∈ t • P.body} → v = 0 := by
  constructor
  · rintro h v hv ⟨ℓ₁, h₁, ℓ₂, h₂, rfl⟩
    exact sub_eq_zero.2 <| h h₁ h₂ <| sub_eq_zero.1 <| by simpa using hv
  · intro h ℓ₁ h₁ ℓ₂ h₂ he
    exact sub_eq_zero.1 <| h _ (by simp [he]) <| Set.sub_mem_sub h₁ h₂

end Relations

section Topology

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Ring R] [AddCommGroup V] [Module R V]
  [Module K V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T1Space V] {M : Submodule R V}
  [DiscreteTopology M] [AddCommGroup G]

/-- The body has finitely many lattice points in a discrete lattice, because it is compact and the
lattice is closed. -/
lemma finite_latticePoints (P : ConvexProgression K M G) : P.latticePoints.Finite :=
  have : DiscreteTopology M.toAddSubgroup := inferInstanceAs (DiscreteTopology M)
  ((AddSubgroup.isClosed_of_discreteTopology (U := M.toAddSubgroup)).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage P.isCompact_body).finite_of_discrete

/-- The finset of points of a convex progression with a discrete lattice. -/
noncomputable def points (P : ConvexProgression K M G) : Finset G :=
  (P.finite_latticePoints.image fun ℓ ↦ P.origin + P.hom ℓ).toFinset

@[simp]
lemma coe_points (P : ConvexProgression K M G) : (P.points : Set G) = P :=
  Set.Finite.coe_toFinset _

@[simp]
lemma mem_points {P : ConvexProgression K M G} {x : G} : x ∈ P.points ↔ x ∈ P :=
  Set.Finite.mem_toFinset _

lemma card_points (P : ConvexProgression K M G) : #P.points = (P : Set G).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

/-- A convex progression has at most as many points as its body has lattice points. -/
lemma ncard_toSet_le (P : ConvexProgression K M G) :
    (P : Set G).ncard ≤ P.latticePoints.ncard := by
  rw [toSet_eq_image]
  exact Set.ncard_image_le P.finite_latticePoints

/-- A convex progression is `1`-proper if and only if it has as many points as its body has lattice
points. -/
lemma isProper_one_iff_ncard (P : ConvexProgression K M G) :
    P.IsProper 1 ↔ (P : Set G).ncard = P.latticePoints.ncard := by
  rw [toSet_eq_image, Set.ncard_image_iff P.finite_latticePoints, IsProper, one_smul]
  exact ⟨(add_right_injective P.origin).comp_injOn, Set.InjOn.of_comp⟩

@[simp]
lemma points_vadd [DecidableEq G] (c : G) (P : ConvexProgression K M G) :
    (c +ᵥ P).points = c +ᵥ P.points :=
  coe_injective <| by simp

end Topology

section Module

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Semiring R] [AddCommMonoid V]
  [Module R V] [Module K V] [TopologicalSpace V] {M : Submodule R V} [AddCommGroup G]

/-- Every convex progression is `0`-proper, because `0 • body` contains no lattice point other
than `0`. -/
@[simp]
protected lemma IsProper.zero (P : ConvexProgression K M G) : P.IsProper 0 :=
  (Set.subsingleton_singleton.anti fun ℓ hℓ ↦ by
    simpa using Set.zero_smul_set_subset P.body hℓ).injOn _

end Module

section Field

variable {K R V G : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Semiring R]
  [AddCommGroup V] [Module R V] [Module K V] [TopologicalSpace V] {M : Submodule R V}
  [AddCommGroup G] {P : ConvexProgression K M G}

/-- Being `b`-proper implies being `a`-proper for all `0 ≤ a ≤ b`. -/
@[gcongr]
lemma IsProper.mono {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (h : P.IsProper b) : P.IsProper a :=
  Set.InjOn.mono
    (fun _ hℓ ↦ (P.convex_body.starConvex P.zero_mem_body).smul_subset_smul ha hab hℓ) h

end Field

end ConvexProgression
