module

public import Mathlib.Algebra.Order.Module.Pointwise
public import Mathlib.Order.Interval.Set.OrderIso

public section

open scoped Pointwise

namespace Set
variable {M₀ N : Type*} [Preorder M₀] [Preorder N] [GroupWithZero M₀] [Zero N]
  [MulActionWithZero M₀ N] [PosSMulMono M₀ N] [PosSMulReflectLE M₀ N] {a : M₀}

@[simp]
lemma smul_Icc_of_pos (ha : 0 < a) (b c : N) : a • Icc b c = Icc (a • b) (a • c) :=
  (OrderIso.smulRight ha).image_Icc b c

end Set
