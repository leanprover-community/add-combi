module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension of a submodule

## Main definitions

* `Submodule.finrank`: the dimension of a submodule as a natural number.
-/

public section

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The dimension of a submodule -/
@[expose]
protected noncomputable def Submodule.finrank (s : Submodule R M) : ℕ := Module.finrank R s

namespace Submodule
section Semiring
variable {s t : Submodule R M}

lemma finrank_eq_moduleFinrank (s : Submodule R M) : s.finrank = Module.finrank R s := rfl

@[simp] lemma finrank_bot [Nontrivial R] : (⊥ : Submodule R M).finrank = 0 := _root_.finrank_bot R M

@[simp]
lemma finrank_top : (⊤ : Submodule R M).finrank = Module.finrank R M := _root_.finrank_top R M

lemma finrank_map_of_injective {f : M →ₗ[R] N} (hf : Function.Injective f) (s : Submodule R M) :
    (s.map f).finrank = s.finrank :=
  (equivMapOfInjective f hf s).symm.finrank_eq

@[gcongr]
lemma finrank_mono' [StrongRankCondition R] [Module.Finite R t] (h : s ≤ t) :
    s.finrank ≤ t.finrank :=
  finrank_mono h

end Semiring

section Ring
variable {R M : Type*} [Ring R] [StrongRankCondition R] [AddCommGroup M] [Module R M]
  {s : Submodule R M}

@[simp]
lemma finrank_eq_zero_iff [IsDomain R] [Module.IsTorsionFree R M] [Module.Finite R s] :
    s.finrank = 0 ↔ s = ⊥ :=
  Submodule.finrank_eq_zero

end Ring

section DivisionRing
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma finrank_strictMono' : StrictMono (Submodule.finrank : Submodule K V → ℕ) :=
  fun _ _ h ↦ finrank_lt_finrank_of_lt h

end DivisionRing
end Submodule
