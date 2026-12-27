module

public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Dimension of a submodule

## Main definitions

* `Submodule.finrank`: the dimension of a submodule as a natural number.
-/

public section

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The dimension of a submodule -/
@[expose]
protected noncomputable def Submodule.finrank (s : Submodule R M) : ℕ := Module.finrank R s
