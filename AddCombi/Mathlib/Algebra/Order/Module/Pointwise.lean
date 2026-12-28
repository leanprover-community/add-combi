module

public import Mathlib.Algebra.Order.Module.Pointwise
public import Mathlib.Order.Interval.Set.OrderIso

import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set

public section

open scoped Pointwise

namespace Set
variable {M₀ N : Type*} [GroupWithZero M₀] [Zero N] [MulActionWithZero M₀ N] {a : M₀} {b c : N}

section Preorder
variable [Preorder M₀] [Preorder N] [PosSMulMono M₀ N] [PosSMulReflectLE M₀ N]

@[simp]
lemma smul_Icc_of_pos (ha : 0 < a) (b c : N) : a • Icc b c = Icc (a • b) (a • c) :=
  (OrderIso.smulRight ha).image_Icc b c

end Preorder

section PartialOrder
variable [PartialOrder M₀] [PartialOrder N] [PosSMulMono M₀ N] [PosSMulReflectLE M₀ N]

@[simp]
lemma smul_Icc_of_nonneg (ha : 0 ≤ a) (hbc : b ≤ c) : a • Icc b c = Icc (a • b) (a • c) := by
  obtain rfl | ha := ha.eq_or_lt <;> simp [*, Set.singleton_zero]

end PartialOrder
end Set
