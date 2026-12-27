module

public import AddCombi.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Dimension of the affine span of a set

## Main definitions

* `AffineSpace.finrank`: the dimension of the affine span of a set.
-/

public section

open scoped Pointwise

namespace AffineSpace
variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] {s : Set P}
  {S : Submodule k V}

variable (k) in
/-- The dimension of the affine span over `ℤ` of a subset of an additive group. -/
@[expose]
noncomputable def finrank (s : Set P) : ℕ := (vectorSpan k s).finrank

variable (k) in
@[simp]
lemma finrank_vadd_set (s : Set P) (v : V) : finrank k (v +ᵥ s) = finrank k s := by simp [finrank]

variable (k) in
@[simp] lemma finrank_empty [Nontrivial k] : finrank k (∅ : Set P) = 0 := by
  rw [finrank, vectorSpan_empty]
  exact finrank_bot k V

variable [StrongRankCondition k]

lemma finrank_le_submoduleFinrank [Module.Finite k S] (q : P) (hs : ∀ p ∈ s, p -ᵥ q ∈ S) :
    finrank k s ≤ S.finrank := by
  refine Submodule.finrank_mono ?_
  simpa [vectorSpan, Submodule.span_le, Set.vsub_subset_iff]
    using fun a ha b hb ↦ S.sub_mem (hs _ ha) (hs _ hb)

lemma finrank_le_moduleFinrank [Module.Finite k V] : finrank k s ≤ Module.finrank k V :=
  (vectorSpan k s).finrank_le

/-- Translating a subset of a subgroup `H` within the ambient group does not change the dimension of
its affine span over `ℤ`. -/
lemma finrank_image_coe_add {G : Type*} [AddCommGroup G] {H : AddSubgroup G} (A : Set H) (x : G) :
    finrank ℤ ((fun a : H ↦ (a : G) + x) '' A) = finrank ℤ A := by
  classical
  calc
    _ = finrank ℤ (x +ᵥ Subtype.val '' A) := by
      simp [← Set.image_vadd, Set.image_image, add_comm]
    _ = finrank ℤ (Subtype.val '' A) := by rw [finrank_vadd_set]
    _ = ((vectorSpan ℤ A).map H.subtype.toIntLinearMap).finrank := by
      simp only [finrank, vectorSpan, Submodule.map_span, AddMonoidHom.coe_toIntLinearMap,
        AddSubgroup.subtype_apply]
      congr! 2
      symm
      exact Set.image_image2_distrib fun _ _ ↦ rfl
    _ = finrank ℤ A := (Submodule.equivMapOfInjective _ Subtype.val_injective _).symm.finrank_eq

end AffineSpace
