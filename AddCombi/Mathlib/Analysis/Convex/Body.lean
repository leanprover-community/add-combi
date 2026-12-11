/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Tactic.Rify
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Lattice points of convex bodies

Let `L : Submodule ℤ V` be a discrete subgroup of a real topological vector space `V`. The lattice
points of a convex body `𝒦` in `V` are the `ℓ : L` that lie in `𝒦`. They form a finset because `𝒦`
is compact and `L` is closed.

In `ι → ℝ`, the standard lattice is `span ℤ (Set.range (Pi.basisFun ℝ ι))`, whose points are the
`x` with integer coordinates. Its coordinates are given by the linear equivalence
`((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun` with `ι → ℤ`.

## Main definitions

* `ConvexBody.latticePoints L 𝒦`: The finset of the lattice points `ℓ : L` of the convex body `𝒦`.
* `ConvexBody.box B`: The box of the `x : ι → ℝ` with `0 ≤ x` and `x i ≤ B i` for all `i`.

## Main statements

* `Submodule.discreteTopology_span_range_basisFun`: The standard lattice in `ι → ℝ` is discrete.
* `ConvexBody.latticePoints_box`: The lattice points of `ConvexBody.box B` in the standard lattice
  are the points with coordinates `ℓ : ι → ℤ` such that `0 ≤ ℓ` and `ℓ i ≤ B i` for all `i`.
* `ConvexBody.natCast_smul_box`: Scaling `ConvexBody.box B` by `t` gives `ConvexBody.box (t • B)`.
* `ConvexBody.nsmul_latticePoints_box`: The `t`-fold sumset of the lattice points of
  `ConvexBody.box B` is the finset of the lattice points of `ConvexBody.box (t • B)`.

## TODO

Remove `Submodule.discreteTopology_span_range_basisFun` once Mathlib has the instance
`Submodule.IsLattice.discreteTopology_int`, which applies to the standard lattice through
`Submodule.IsFullLattice.span_range_basis`.

## Tags

convex body, lattice points, box
-/

public section

open Finset Module Submodule
open scoped Pointwise

namespace ConvexBody

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [T1Space V] {L : Submodule ℤ V} [DiscreteTopology L] {𝒦 : ConvexBody V} {ℓ : L}

private lemma finite_setOf_coe_mem (L : Submodule ℤ V) [DiscreteTopology L] (𝒦 : ConvexBody V) :
    {ℓ : L | (ℓ : V) ∈ 𝒦}.Finite :=
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  ((AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage 𝒦.isCompact).finite_of_discrete

/-- The lattice points of a convex body `𝒦` with respect to a discrete subgroup `L` are the `ℓ : L`
that lie in `𝒦`. They form a finset because `𝒦` is compact and `L` is closed. -/
noncomputable def latticePoints (L : Submodule ℤ V) [DiscreteTopology L] (𝒦 : ConvexBody V) :
    Finset L :=
  (finite_setOf_coe_mem L 𝒦).toFinset

@[simp]
lemma mem_latticePoints : ℓ ∈ 𝒦.latticePoints L ↔ (ℓ : V) ∈ 𝒦 := by
  simp [latticePoints]

lemma latticePoints_mono {𝒦₁ 𝒦₂ : ConvexBody V} (h : 𝒦₁ ≤ 𝒦₂) :
    𝒦₁.latticePoints L ⊆ 𝒦₂.latticePoints L := by
  intro ℓ hℓ
  rw [mem_latticePoints] at *
  exact h hℓ

@[simp]
lemma latticePoints_zero_smul [ContinuousSMul ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]
    (𝒦 : ConvexBody V) : ((0 : ℝ) • 𝒦).latticePoints L = {0} := by
  ext ℓ
  rw [mem_latticePoints, ← SetLike.mem_coe, coe_smul, Set.zero_smul_set 𝒦.nonempty]
  simp

end ConvexBody

private lemma Submodule.coe_span_range_basisFun {ι : Type*} [Finite ι] :
    (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)) =
      Set.range fun (v : ι → ℤ) i ↦ (v i : ℝ) := by
  ext x
  simp [Basis.mem_span_iff_repr_mem, funext_iff, Classical.skolem]

/-- The standard lattice `span ℤ (Set.range (Pi.basisFun ℝ ι))` in `ι → ℝ` is discrete. -/
instance Submodule.discreteTopology_span_range_basisFun {ι : Type*} [Finite ι] :
    DiscreteTopology (span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
  rw [← SetLike.isDiscrete_iff_discreteTopology, coe_span_range_basisFun,
    isDiscrete_iff_discreteTopology]
  exact (Topology.IsClosedEmbedding.piMap fun _ ↦ Int.isClosedEmbedding_coe_real).isEmbedding
    |>.toHomeomorph.symm.isEmbedding.discreteTopology

namespace ConvexBody

variable {ι : Type*}

/-- The box with dimensions `B` is the convex body of the `x : ι → ℝ` with `0 ≤ x` and `x i ≤ B i`
for all `i`. -/
@[expose]
def box (B : ι → ℕ) : ConvexBody (ι → ℝ) where
  carrier := Set.Icc 0 fun i ↦ (B i : ℝ)
  convex' := convex_Icc ..
  isCompact' := isCompact_Icc
  nonempty' := Set.nonempty_Icc.2 fun _ ↦ by simp

@[simp]
lemma coe_box (B : ι → ℕ) : (box B : Set (ι → ℝ)) = Set.Icc 0 fun i ↦ (B i : ℝ) := rfl

@[simp]
lemma zero_mem_box (B : ι → ℕ) : 0 ∈ box B := by
  simp [← SetLike.mem_coe, Pi.le_def]

/-- Scaling the box with dimensions `B` by `t` gives the box with dimensions `t • B`. -/
@[simp]
lemma natCast_smul_box (t : ℕ) (B : ι → ℕ) : (t : ℝ) • box B = box (t • B) := by
  ext x
  obtain rfl | ht := t.eq_zero_or_pos
  · simp [Set.zero_smul_set, Pi.le_def, ← Pi.zero_def]
  · simp [Set.mem_smul_set_iff_inv_smul_mem₀, ht.ne', Pi.le_def, inv_mul_le_iff₀, ht]

variable [Fintype ι]

/-- The lattice points of the box with dimensions `B` in the standard lattice are the points with
coordinates `ℓ : ι → ℤ` such that `0 ≤ ℓ` and `ℓ i ≤ B i` for all `i`. -/
lemma latticePoints_box [DecidableEq ι] (B : ι → ℕ) :
    (box B).latticePoints (span ℤ (Set.range (Pi.basisFun ℝ ι))) =
      (Icc 0 fun i ↦ (B i : ℤ)).map
        ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm.toEquiv.toEmbedding := by
  ext ℓ
  rw [mem_latticePoints, ← SetLike.mem_coe, coe_box, Finset.mem_map_equiv]
  simp only [Set.mem_Icc, mem_Icc, Pi.le_def, Pi.zero_apply, LinearEquiv.coe_toEquiv_symm,
    LinearEquiv.symm_symm]
  rify
  simp only [Basis.equivFun_apply, ← eq_intCast (algebraMap ℤ ℝ), Basis.restrictScalars_repr_apply,
    Pi.basisFun_repr]

private lemma Icc_zero_add_Icc_zero [DecidableEq ι] (B₁ B₂ : ι → ℕ) :
    (Icc 0 fun i ↦ (B₁ i : ℤ)) + (Icc 0 fun i ↦ (B₂ i : ℤ)) = Icc 0 fun i ↦ ((B₁ + B₂) i : ℤ) := by
  ext ℓ
  simp only [mem_add, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.add_apply]
  constructor
  · rintro ⟨ℓ₁, h₁, ℓ₂, h₂, rfl⟩
    grind [Pi.add_apply]
  · rintro ⟨h₀, h⟩
    refine ⟨fun i ↦ min (ℓ i) (B₁ i), by grind, fun i ↦ ℓ i - min (ℓ i) (B₁ i), by grind, ?_⟩
    ext i
    simp

/-- The sumset of the lattice points of the boxes with dimensions `B₁` and `B₂` is the finset of the
lattice points of the box with dimensions `B₁ + B₂`. -/
lemma latticePoints_box_add (B₁ B₂ : ι → ℕ) :
    (box B₁).latticePoints (span ℤ (Set.range (Pi.basisFun ℝ ι))) +
        (box B₂).latticePoints (span ℤ (Set.range (Pi.basisFun ℝ ι))) =
      (box (B₁ + B₂)).latticePoints (span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
  classical
  simp only [latticePoints_box, map_eq_image, ← Icc_zero_add_Icc_zero]
  exact (image_add ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm).symm

/-- The `t`-fold sumset of the lattice points of the box with dimensions `B` is the finset of the
lattice points of the box with dimensions `t • B`. -/
lemma nsmul_latticePoints_box (t : ℕ) (B : ι → ℕ) :
    t • (box B).latticePoints (span ℤ (Set.range (Pi.basisFun ℝ ι))) =
      (box (t • B)).latticePoints (span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
  classical
  induction t with
  | zero => simp [latticePoints_box, ← Pi.zero_def, singleton_zero]
  | succ t ih => rw [succ_nsmul, ih, succ_nsmul B, latticePoints_box_add]

end ConvexBody


