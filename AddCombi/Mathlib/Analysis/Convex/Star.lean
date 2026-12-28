module

public import Mathlib.Analysis.Convex.Star

public section

open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E} {a b : 𝕜}

lemma StarConvex.smul_subset_smul (hs : StarConvex 𝕜 0 s) (ha : 0 ≤ a) (hab : a ≤ b) :
    a • s ⊆ b • s := by
  obtain rfl | ha := ha.eq_or_lt
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨0, hs.mem ⟨x, hx⟩, by simp⟩
  have hb := ha.trans_le hab
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hb.ne', ← mul_smul]
  exact hs.smul_mem hx (by positivity) (inv_mul_le_one_of_le₀ hab hb.le)
