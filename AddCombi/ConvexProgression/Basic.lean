/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Separation.Basic

import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Convex progressions

Let `K` be an ordered field, `V` a `K`-module and `M : Submodule R V` a lattice in `V`. A convex
progression in an abelian group `G` with lattice `M` is given by an `origin : G`, a homomorphism
`hom : M →+ G` and a compact `K`-convex set `body` in `V`. Its points are the elements
`origin + hom ℓ`, where `ℓ` is a lattice point of `body`, that is an `ℓ : M` that lies in `body`. We
write `x ∈ P` when `x` is a point of `P`. It is `t`-proper, written `P.IsProper t`, when `hom` is
injective on the lattice points of `t • body`.

The lattice points of the body form a finite set when `M` is discrete. If `R` is discrete in `K`,
every `M` with `[M.IsLattice K]` is discrete, but this is not yet in Mathlib.

## Main definitions

* `ConvexProgression K M G`: a convex progression in `G` with lattice `M`, whose body is compact
  and `K`-convex.
* `ConvexProgression.latticePoints`: the lattice points of the body.
* `ConvexProgression.toSet`: the set of points of a convex progression.
* `ConvexProgression.IsProper t`: `hom` is injective on the lattice points of `t • body`.

## Main statements

* `ConvexProgression.finite_latticePoints`: the body has finitely many lattice points in a discrete
  lattice.
* `ConvexProgression.isProper_one_iff_ncard`: a convex progression is `1`-proper if and only if it
  has as many points as its body has lattice points.
* `ConvexProgression.IsProper.mono`: if the body contains `0`, then being `b`-proper implies being
  `a`-proper for all `0 ≤ a ≤ b`.

## References

* B. Green, *Notes on progressions and convex geometry*.
* T. Tao and V. H. Vu, *John-type theorems for generalized arithmetic progressions and iterated
  sumsets*, Advances in Mathematics 219 (2008), 428–449.
* P. van Hintum and P. Keevash, *Locality in sumsets*, Section 3.2.

## TODO

Assume `[M.IsLattice K]` instead of `[DiscreteTopology M]` in `finite_latticePoints` once Mathlib
shows that lattices are discrete.

## Tags

convex progression, lattice points, additive combinatorics
-/

public section

open scoped Pointwise

/-- A convex progression with lattice `M`: the set of the elements `origin + hom ℓ`, where `ℓ : M`
lies in the compact `K`-convex set `body`. -/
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
lemma mem_coe {x : G} : x ∈ (P : Set G) ↔ x ∈ P := .rfl

/-- The points of a convex progression are the image of the lattice points of its body. -/
lemma coe_eq_image (P : ConvexProgression K M G) :
    (P : Set G) = (fun ℓ ↦ P.origin + P.hom ℓ) '' P.latticePoints :=
  rfl

/-- A convex progression has at most as many points as its body has lattice points. -/
lemma ncard_coe_le (hP : P.latticePoints.Finite) :
    (P : Set G).ncard ≤ P.latticePoints.ncard := by
  rw [coe_eq_image]
  exact Set.ncard_image_le hP

/-- A convex progression is `t`-proper if `hom` is injective on the lattice points of
`t • body`. -/
@[expose]
def IsProper (t : K) (P : ConvexProgression K M G) : Prop :=
  Set.InjOn P.hom {ℓ : M | (ℓ : V) ∈ t • P.body}

end Semiring

section Topology

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Ring R] [AddCommGroup V] [Module R V]
  [SMul K V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T1Space V] {M : Submodule R V}
  [DiscreteTopology M] [AddCommGroup G]

/-- The body has finitely many lattice points in a discrete lattice, because it is compact and the
lattice is closed. -/
lemma finite_latticePoints (P : ConvexProgression K M G) : P.latticePoints.Finite :=
  have : DiscreteTopology M.toAddSubgroup := inferInstanceAs (DiscreteTopology M)
  ((AddSubgroup.isClosed_of_discreteTopology (U := M.toAddSubgroup)).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage P.isCompact_body).finite_of_discrete

end Topology

section Module

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Semiring R] [AddCommMonoid V]
  [Module R V] [Module K V] [TopologicalSpace V] {M : Submodule R V} [AddCommGroup G]
  {P : ConvexProgression K M G}

/-- A convex progression is `1`-proper if and only if it has as many points as its body has lattice
points. -/
lemma isProper_one_iff_ncard (hP : P.latticePoints.Finite) :
    P.IsProper 1 ↔ (P : Set G).ncard = P.latticePoints.ncard := by
  rw [coe_eq_image, Set.ncard_image_iff hP, IsProper, one_smul]
  exact ⟨(add_right_injective P.origin).comp_injOn, Set.InjOn.of_comp⟩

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

omit [TopologicalSpace V] in
/-- Scaling a convex set containing `0` by `0 ≤ a ≤ b` gives nested sets. -/
private lemma _root_.Convex.smul_subset_smul_of_zero_mem {s : Set V} (hs : Convex K s)
    (h₀ : 0 ∈ s) {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) : a • s ⊆ b • s := by
  obtain rfl | hb := (ha.trans hab).eq_or_lt
  · rw [le_antisymm hab ha]
  rw [(by field_simp : a = b * (a / b)), mul_smul]
  refine Set.smul_set_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hs.smul_mem_of_zero_mem h₀ hx ⟨div_nonneg ha hb.le, div_le_one_of_le₀ hab hb.le⟩

/-- If the body contains `0`, then being `b`-proper implies being `a`-proper for all
`0 ≤ a ≤ b`. -/
@[gcongr]
lemma IsProper.mono (h₀ : 0 ∈ P.body) {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (h : P.IsProper b) :
    P.IsProper a :=
  Set.InjOn.mono (fun _ hℓ ↦ P.convex_body.smul_subset_smul_of_zero_mem h₀ ha hab hℓ) h

end Field

end ConvexProgression
