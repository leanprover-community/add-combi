/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.ConvexProgression.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import AddCombi.Mathlib.Order.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.Rify
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Generalized arithmetic progressions

A generalized arithmetic progression (GAP) in an abelian group `G` is a set of the form
`{a + ∑ i, w i • step i | 0 ≤ w ≤ bound}` for an origin `a`, steps `step : ι → G` and bounds
`bound : ι → ℕ` indexed by a finite type `ι`. It is the convex progression whose body is the box
`Set.Icc 0 bound` in `ι → ℝ` and whose lattice is `ι → ℤ`. It is `1`-proper when these sums are
distinct.

## Main definitions

* `GAP.stepsHom`: the homomorphism from `ι → ℤ` to `G` given by a family of steps.
* `GAP ι G`: a generalized arithmetic progression in `G` with steps indexed by `ι`, not necessarily
  proper.
* `GAP.toFinset`: the finset of points.
* `GAP.eval`: the point with given coefficients.
* `GAP.size`: the number `∏ i, (P.bound i + 1)` of coefficient vectors.
* `GAP.append`: the concatenation of two progressions, with steps indexed by `ι ⊕ κ`.
* `GAP.cons a P`: the progression `P` with the step `a` of length `2` added, with steps indexed by
  `Option ι`.
* `GAP.difference P`: the progression with the steps of `P`, the bound `2 • P.bound` and the origin
  `-∑ i, P.bound i • P.step i`.
* `GAP.relations`: the kernel of `GAP.stepsHom P.step`.

## Main statements

* `GAP.mem_iff_exists_eval`: the points of `P` are the `P.eval w` with `w ≤ P.bound`.
* `GAP.isProper_natCast_iff_card_eq_size`: for a natural number `t`, a GAP `P` is `t`-proper if and
  only if `t • P` has `(t • P).size` elements.
* `GAP.isProper_nsmul_iff`: the multiple `s • P` is `t`-proper if and only if `P` is `s * t`-proper.
* `GAP.mem_append` and `GAP.toFinset_append`: the points of `GAP.append P Q` are the sums of a
  point of `P` and a point of `Q`.
* `GAP.mem_succ_nsmul` and `GAP.toFinset_nsmul`: the points of `t • P` are the sums of `t` points
  of `P`.
* `GAP.mem_vadd` and `GAP.toFinset_vadd`: the points of `c +ᵥ P` are the translates by `c` of the
  points of `P`.
* `GAP.mem_cons` and `GAP.toFinset_cons`: the points of `GAP.cons a P` are `{0, a} + P`.
* `GAP.mem_difference` and `GAP.toFinset_difference`: the points of `P.difference` are `P - P`.
* `GAP.isProper_natCast_iff_relations`: for a natural number `t`, a progression is `t`-proper if and
  only if no nonzero relation `v` has `|v i| ≤ t * P.bound i` for all `i`.

## Implementation notes

`GAP ι G` extends `ConvexProgression`, and the fields `hom_eq` and `body_eq` fix its homomorphism
and its body in terms of `step` and `bound`. The lattice `ι → ℤ` is
`span ℤ (Set.range (Pi.basisFun ℝ ι))`, with coordinates given by
`((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun`.

## References

* T. Tao and V. H. Vu, *Additive combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, Definition 0.2.
* Y. Bilu, *Structure of sets with small sumset*, Astérisque 258 (1999), 77–108, Section 1.

## Tags

generalized arithmetic progression, proper progression, additive combinatorics
-/

public section

open Finset Module Submodule
open scoped Pointwise

namespace GAP

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

/-- The homomorphism `(ι → ℤ) →+ G` given by steps `step : ι → G`: the integer linear combination
`Fintype.linearCombination ℤ step`. -/
def stepsHom (step : ι → G) : (ι → ℤ) →+ G :=
  (Fintype.linearCombination ℤ step).toAddMonoidHom

lemma stepsHom_apply (step : ι → G) (v : ι → ℤ) : stepsHom step v = ∑ i, v i • step i :=
  Fintype.linearCombination_apply ℤ step v

end GAP

/-- A generalized arithmetic progression: the convex progression whose homomorphism is
`GAP.stepsHom step` in the integer coordinates of the standard lattice and whose body is the box
`Set.Icc 0 bound`. Its points are the `origin + ∑ i, w i • step i` with `w ≤ bound`. -/
structure GAP (ι G : Type*) [Fintype ι] [AddCommGroup G]
    extends ConvexProgression ℝ (span ℤ (Set.range (Pi.basisFun ℝ ι))) G where
  /-- The steps. -/
  step : ι → G
  /-- The largest coefficient of each step. The length of the step `i` is `bound i + 1`. -/
  bound : ι → ℕ
  hom := (GAP.stepsHom step).comp
    ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.toLinearMap.toAddMonoidHom
  body := Set.Icc 0 fun i ↦ (bound i : ℝ)
  convex_body := by exact convex_Icc ..
  isCompact_body := by exact isCompact_Icc
  /-- The homomorphism of the convex progression is given by the steps. -/
  hom_eq : hom = (GAP.stepsHom step).comp
    ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.toLinearMap.toAddMonoidHom := by rfl
  /-- The body of the convex progression is the box of the bounds. -/
  body_eq : body = Set.Icc 0 fun i ↦ (bound i : ℝ) := by rfl

namespace GAP

attribute [simp] hom_eq body_eq

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommGroup G]

/-- The point `origin + ∑ i, w i • step i`. -/
@[expose]
def eval (P : GAP ι G) (w : ι → ℕ) : G := P.origin + ∑ i, w i • P.step i

/-- The points of a progression are those of its convex progression. -/
instance : Membership G (GAP ι G) where
  mem P x := x ∈ P.toConvexProgression

/-- The number `∏ i, (P.bound i + 1)` of coefficient vectors `w ≤ P.bound` of a GAP. -/
@[expose]
def size (P : GAP ι G) : ℕ := ∏ i, (P.bound i + 1)

/-- The multiple `t • P` of a progression multiplies the origin and the bound by `t`, so that its
points are the sums of `t` points of `P`. -/
instance : SMul ℕ (GAP ι G) where
  smul t P :=
    { origin := t • P.origin, hom := P.hom, step := P.step, bound := t • P.bound,
      hom_eq := P.hom_eq }

/-- The concatenation of two progressions adds the origins and concatenates the steps and the
bounds, so that its points are the sums of a point of `P` and a point of `Q`. -/
@[expose]
noncomputable def append (P : GAP ι G) (Q : GAP κ G) : GAP (ι ⊕ κ) G :=
  { origin := P.origin + Q.origin, step := Sum.elim P.step Q.step,
    bound := Sum.elim P.bound Q.bound }

/-- The translate `c +ᵥ P` of a progression adds `c` to the origin. -/
instance : VAdd G (GAP ι G) where
  vadd c P := { P with origin := c + P.origin }

/-! ### The box -/

omit [Fintype ι] in
/-- The lattice points of the box `Set.Icc 0 B` are the points with integer coordinates in
`Set.Icc 0 B`. -/
private lemma setOf_mem_Icc_eq_image [Finite ι] (B : ι → ℕ) :
    {ℓ : span ℤ (Set.range (Pi.basisFun ℝ ι)) | (ℓ : ι → ℝ) ∈ Set.Icc 0 fun i ↦ (B i : ℝ)} =
      ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm '' Set.Icc 0 fun i ↦ (B i : ℤ) := by
  ext ℓ
  rw [LinearEquiv.image_symm_eq_preimage]
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  rify
  simp only [Basis.equivFun_apply, ← eq_intCast (algebraMap ℤ ℝ), Basis.restrictScalars_repr_apply,
    Pi.basisFun_repr]

omit [Fintype ι] in
/-- Scaling the box `Set.Icc 0 B` by `t` gives the box `Set.Icc 0 (t • B)`. -/
private lemma natCast_smul_Icc (t : ℕ) (B : ι → ℕ) :
    (t : ℝ) • Set.Icc (0 : ι → ℝ) (fun i ↦ (B i : ℝ)) = Set.Icc 0 fun i ↦ ((t • B) i : ℝ) := by
  ext x
  obtain rfl | ht := t.eq_zero_or_pos
  · simp [Set.zero_smul_set, Pi.le_def, ← Pi.zero_def]
  · simp [Set.mem_smul_set_iff_inv_smul_mem₀, ht.ne', Pi.le_def, inv_mul_le_iff₀, ht]

/-! ### Points -/

@[simp]
lemma mem_toConvexProgression {P : GAP ι G} {x : G} : x ∈ P.toConvexProgression ↔ x ∈ P := .rfl

/-- The set of points of a GAP. -/
@[expose, coe]
def toSet (P : GAP ι G) : Set G := {x | x ∈ P}

instance : CoeTC (GAP ι G) (Set G) := ⟨toSet⟩

@[simp, norm_cast]
lemma mem_coe {P : GAP ι G} {x : G} : x ∈ (P : Set G) ↔ x ∈ P := .rfl

@[simp]
lemma coe_toConvexProgression (P : GAP ι G) : (P.toConvexProgression : Set G) = P := rfl

/-- The lattice points of the body of a GAP `P` are the points with integer coordinates `v` with
`0 ≤ v ≤ P.bound`. -/
private lemma latticePoints_eq (P : GAP ι G) :
    P.latticePoints =
      ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm '' Set.Icc 0 fun i ↦ (P.bound i : ℤ) := by
  rw [ConvexProgression.latticePoints, body_eq, setOf_mem_Icc_eq_image]

/-- The homomorphism of a GAP sends the lattice point with integer coordinates `v` to
`GAP.stepsHom P.step v`. -/
private lemma hom_equivFun_symm (P : GAP ι G) (v : ι → ℤ) :
    P.hom (((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm v) = stepsHom P.step v := by
  rw [hom_eq]
  exact congrArg (stepsHom P.step) (LinearEquiv.apply_symm_apply _ v)

/-- The points of a GAP are the `P.origin + GAP.stepsHom P.step v` with integer coefficients
`0 ≤ v ≤ P.bound`. -/
private lemma mem_iff_exists_mem_Icc {P : GAP ι G} {x : G} :
    x ∈ P ↔ ∃ v ∈ Set.Icc 0 fun i ↦ (P.bound i : ℤ), P.origin + stepsHom P.step v = x := by
  rw [← mem_toConvexProgression, ConvexProgression.mem_def, latticePoints_eq, Set.exists_mem_image]
  simp only [hom_equivFun_symm]

/-- The point of a GAP with prescribed coefficients, read through `GAP.stepsHom`. -/
lemma eval_eq_stepsHom (P : GAP ι G) (w : ι → ℕ) :
    P.eval w = P.origin + stepsHom P.step fun i ↦ (w i : ℤ) := by
  simp [eval, stepsHom_apply]

/-- The points of a progression are the `P.eval w` with `w ≤ P.bound`. -/
lemma mem_iff_exists_eval {P : GAP ι G} {x : G} : x ∈ P ↔ ∃ w ≤ P.bound, P.eval w = x := by
  simp only [mem_iff_exists_mem_Icc, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨v, ⟨h₀, hv⟩, rfl⟩
    refine ⟨fun i ↦ (v i).toNat, fun i ↦ by grind [h₀ i, hv i], ?_⟩
    rw [eval_eq_stepsHom]
    congr with i
    grind [h₀ i]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun i ↦ (w i : ℤ), ⟨fun i ↦ by simp, fun i ↦ by grind [hw i]⟩,
      (eval_eq_stepsHom ..).symm⟩

lemma origin_mem (P : GAP ι G) : P.origin ∈ P :=
  mem_iff_exists_eval.2 ⟨0, zero_le, by simp [eval]⟩

/-! ### The finset of points and the size of a progression -/

/-- The body of a GAP has finitely many lattice points. -/
lemma finite_latticePoints (P : GAP ι G) : P.latticePoints.Finite := by
  classical
  rw [latticePoints_eq]
  exact (Set.finite_Icc _ _).image _

/-- The body of a GAP `P` has `P.size` lattice points. -/
private lemma ncard_latticePoints (P : GAP ι G) : P.latticePoints.ncard = P.size := by
  classical
  rw [latticePoints_eq, Set.ncard_image_of_injective _ (LinearEquiv.injective _), ← coe_Icc,
    Set.ncard_coe_finset]
  simp [size, Pi.card_Icc]

/-- The finset of points of a GAP. -/
noncomputable def toFinset (P : GAP ι G) : Finset G :=
  (P.finite_latticePoints.image fun ℓ ↦ P.origin + P.hom ℓ).toFinset

@[simp]
lemma coe_toFinset (P : GAP ι G) : (P.toFinset : Set G) = P :=
  Set.Finite.coe_toFinset _

@[simp]
lemma mem_toFinset {P : GAP ι G} {x : G} : x ∈ P.toFinset ↔ x ∈ P :=
  Set.Finite.mem_toFinset _

private lemma card_toFinset (P : GAP ι G) : #P.toFinset = (P : Set G).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

/-- A GAP `P` has at most `P.size` elements. -/
lemma card_le_size (P : GAP ι G) : #P.toFinset ≤ P.size := by
  rw [card_toFinset, ← ncard_latticePoints]
  exact ConvexProgression.ncard_coe_le P.finite_latticePoints

/-! ### Concatenation -/

/-- The point of `GAP.append P Q` with coefficients `Sum.elim u v` is the sum of the points of `P`
and of `Q` with coefficients `u` and `v`. -/
private lemma eval_append (P : GAP ι G) (Q : GAP κ G) (u : ι → ℕ) (v : κ → ℕ) :
    (append P Q).eval (Sum.elim u v) = P.eval u + Q.eval v := by
  unfold append
  simp only [eval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact add_add_add_comm _ _ _ _

/-- The points of `GAP.append P Q` are the sums of a point of `P` and a point of `Q`. -/
lemma mem_append {P : GAP ι G} {Q : GAP κ G} {x : G} :
    x ∈ append P Q ↔ ∃ y ∈ P, ∃ z ∈ Q, y + z = x := by
  simp only [mem_iff_exists_eval]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, Sum.elim u v = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
    obtain ⟨hu, hv⟩ := Sum.elim_le_elim_iff.1 hw
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, (eval_append ..).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨Sum.elim u v, Sum.elim_le_elim_iff.2 ⟨hu, hv⟩, eval_append ..⟩

@[simp]
lemma toFinset_append [DecidableEq G] (P : GAP ι G) (Q : GAP κ G) :
    (append P Q).toFinset = P.toFinset + Q.toFinset := by
  ext
  simp [mem_append, mem_add]

lemma size_append (P : GAP ι G) (Q : GAP κ G) : (append P Q).size = P.size * Q.size := by
  unfold append
  simp [size, Fintype.prod_sum_type]

/-! ### Multiples -/

private lemma mem_nsmul {t : ℕ} {P : GAP ι G} {x : G} :
    x ∈ t • P ↔ ∃ w ≤ t • P.bound, t • P.origin + ∑ i, w i • P.step i = x :=
  mem_iff_exists_eval

@[simp]
lemma mem_zero_nsmul {P : GAP ι G} {x : G} : x ∈ 0 • P ↔ x = 0 := by
  simp [mem_nsmul, eq_comm]

/-- The points of `(t + 1) • P` are the sums of a point of `t • P` and a point of `P`. -/
lemma mem_succ_nsmul {t : ℕ} {P : GAP ι G} {x : G} :
    x ∈ (t + 1) • P ↔ ∃ y ∈ t • P, ∃ z ∈ P, y + z = x := by
  simp only [mem_nsmul]
  simp only [mem_iff_exists_eval, eval]
  constructor
  · rintro ⟨w, hw : ∀ i, w i ≤ (t + 1) * P.bound i, rfl⟩
    refine ⟨_, ⟨fun i ↦ min (w i) (t * P.bound i), fun i ↦ min_le_right _ _, rfl⟩, _,
      ⟨fun i ↦ w i - min (w i) (t * P.bound i), fun i ↦ by grind [hw i], rfl⟩, ?_⟩
    rw [add_add_add_comm, ← succ_nsmul, ← sum_add_distrib]
    simp [← add_nsmul, Nat.add_sub_cancel' (min_le_left _ _)]
  · rintro ⟨_, ⟨u, hu : ∀ i, u i ≤ t * P.bound i, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u + v, fun i ↦ (by grind [Pi.add_apply, hu i, hv i] : _ ≤ (t + 1) * P.bound i), ?_⟩
    simp [succ_nsmul, add_nsmul, sum_add_distrib, add_add_add_comm]

/-- The points of `t • P` are the sums of `t` points of `P`. -/
@[simp]
lemma toFinset_nsmul [DecidableEq G] (t : ℕ) (P : GAP ι G) :
    (t • P).toFinset = t • P.toFinset := by
  induction t with
  | zero =>
    ext
    simp
  | succ t ih =>
    ext
    simp [mem_succ_nsmul, succ_nsmul, mem_add, ← ih]

/-! ### Translates -/

/-- The points of `c +ᵥ P` are the translates by `c` of the points of `P`. -/
lemma mem_vadd {c x : G} {P : GAP ι G} : x ∈ c +ᵥ P ↔ ∃ y ∈ P, c + y = x := by
  simp only [mem_iff_exists_eval]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, (add_assoc ..).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, add_assoc ..⟩

@[simp]
lemma toFinset_vadd [DecidableEq G] (c : G) (P : GAP ι G) :
    (c +ᵥ P).toFinset = c +ᵥ P.toFinset := by
  ext
  simp [mem_vadd, mem_vadd_finset]

/-! ### Progressions of subset sums -/

/-- The progression `P` with the step `a` of length `2` added at the index `none`. Its points are
`{0, a} + P`. -/
@[expose, simps]
noncomputable def cons (a : G) (P : GAP ι G) : GAP (Option ι) G where
  origin := P.origin
  step o := o.elim a P.step
  bound o := o.elim 1 P.bound

private lemma eval_cons (a : G) (P : GAP ι G) (n : ℕ) (w : ι → ℕ) :
    (cons a P).eval (fun o ↦ o.elim n w) = n • a + P.eval w := by
  simp only [eval, cons_origin, cons_step, Fintype.sum_option, Option.elim_none, Option.elim_some]
  exact add_left_comm _ _ _

/-- The points of `GAP.cons a P` are the points of `P` and their translates by `a`. -/
lemma mem_cons {a x : G} {P : GAP ι G} : x ∈ cons a P ↔ x ∈ P ∨ ∃ y ∈ P, a + y = x := by
  simp only [mem_iff_exists_eval]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨n, u, rfl⟩ : ∃ (n : ℕ) (u : ι → ℕ), (fun o : Option ι ↦ o.elim n u) = w :=
      ⟨_, _, funext fun o ↦ by cases o <;> rfl⟩
    obtain ⟨hn, hu⟩ := Option.elim_le_elim_iff.1 hw
    rw [eval_cons]
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hn
    · left
      exact ⟨u, hu, by simp⟩
    · right
      exact ⟨_, ⟨u, hu, rfl⟩, by simp⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact ⟨fun o ↦ o.elim 0 w, Option.elim_le_elim_iff.2 ⟨zero_le_one, hw⟩,
        (eval_cons ..).trans (by simp)⟩
    · exact ⟨fun o ↦ o.elim 1 w, Option.elim_le_elim_iff.2 ⟨le_rfl, hw⟩,
        (eval_cons ..).trans (by simp)⟩

@[simp]
lemma toFinset_cons [DecidableEq G] (a : G) (P : GAP ι G) :
    (cons a P).toFinset = {0, a} + P.toFinset := by
  ext
  simp [mem_cons, mem_add]

lemma size_cons (a : G) (P : GAP ι G) : (cons a P).size = 2 * P.size := by
  simp [size, Fintype.prod_option]

/-! ### The progression of differences -/

/-- The progression with the steps of `P`, the bound `2 • P.bound` and the origin
`-∑ i, P.bound i • P.step i`. Its points are `P - P`. -/
@[expose]
def difference (P : GAP ι G) : GAP ι G :=
  { origin := -∑ i, P.bound i • P.step i, hom := P.hom, step := P.step, bound := 2 • P.bound,
    hom_eq := P.hom_eq }

/-- The point of `P.difference` with coefficients `w` is the difference of the points of `P` with
coefficients `u` and `v` when `w + v = u + P.bound`. -/
private lemma eval_difference_eq_sub (P : GAP ι G) {u v w : ι → ℕ}
    (h : ∀ i, w i + v i = u i + P.bound i) : P.difference.eval w = P.eval u - P.eval v := by
  unfold difference
  simp only [eval]
  rw [add_sub_add_left_eq_sub, neg_add_eq_sub, sub_eq_sub_iff_add_eq_add]
  simp only [← sum_add_distrib, ← add_nsmul, h]

/-- The points of `P.difference` are the differences of two points of `P`. -/
lemma mem_difference {P : GAP ι G} {x : G} :
    x ∈ P.difference ↔ ∃ y ∈ P, ∃ z ∈ P, y - z = x := by
  simp only [mem_iff_exists_eval]
  constructor
  · rintro ⟨w, hw : ∀ i, w i ≤ 2 * P.bound i, rfl⟩
    refine ⟨_, ⟨fun i ↦ min (w i) (P.bound i), fun i ↦ min_le_right _ _, rfl⟩, _,
      ⟨fun i ↦ P.bound i + min (w i) (P.bound i) - w i, fun i ↦ by grind, rfl⟩,
      (eval_difference_eq_sub P fun i ↦ by grind [hw i]).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + (P.bound - v),
      fun i ↦ (by grind [Pi.add_apply, Pi.sub_apply, hu i, hv i] : _ ≤ 2 * P.bound i),
      eval_difference_eq_sub P fun i ↦ by grind [Pi.add_apply, Pi.sub_apply, hv i]⟩

@[simp]
lemma toFinset_difference [DecidableEq G] (P : GAP ι G) :
    P.difference.toFinset = P.toFinset - P.toFinset := by
  ext
  simp [mem_difference, mem_sub]

lemma size_difference_le (P : GAP ι G) : P.difference.size ≤ 2 ^ Fintype.card ι * P.size := by
  dsimp only [difference, size, Pi.smul_apply, smul_eq_mul]
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  gcongr
  simp [mul_add]

/-! ### Properness and the lattice of relations -/

/-- The multiple `s • P` is `t`-proper if and only if `P` is `s * t`-proper. For `s = 2` and
`t = 1` this says that `2 • P` is `1`-proper, as in the condition `F₂` of Bilu and in Tao and Vu. -/
lemma isProper_nsmul_iff (s : ℕ) (t : ℝ) (P : GAP ι G) :
    (s • P).IsProper t ↔ P.IsProper (s * t) := by
  rw [ConvexProgression.IsProper, ConvexProgression.IsProper, P.body_eq, mul_comm, mul_smul,
    natCast_smul_Icc]
  rfl

/-- For a natural number `t`, a GAP `P` is `t`-proper if and only if `t • P` has `(t • P).size`
elements. -/
lemma isProper_natCast_iff_card_eq_size (t : ℕ) (P : GAP ι G) :
    P.IsProper (t : ℝ) ↔ #(t • P).toFinset = (t • P).size := by
  rw [← mul_one (t : ℝ), ← isProper_nsmul_iff, card_toFinset, ← ncard_latticePoints]
  exact ConvexProgression.isProper_one_iff_ncard (t • P).finite_latticePoints

/-- The lattice of relations among the steps of a GAP: the kernel of `GAP.stepsHom P.step`, that
is, the integer vectors `v` with `∑ i, v i • P.step i = 0`. -/
@[expose]
def relations (P : GAP ι G) : AddSubgroup (ι → ℤ) := (stepsHom P.step).ker

omit [Fintype ι] in
/-- A homomorphism from `ι → ℤ` is injective on the box `0 ≤ v ≤ B` if and only if its kernel
contains no nonzero `v` with `|v i| ≤ B i` for all `i`. -/
private lemma _root_.AddMonoidHom.injOn_Icc_iff (f : (ι → ℤ) →+ G) (B : ι → ℕ) :
    Set.InjOn f (Set.Icc 0 fun i ↦ (B i : ℤ)) ↔ ∀ v ∈ f.ker, (∀ i, |v i| ≤ B i) → v = 0 := by
  simp only [Set.InjOn, Set.mem_Icc, Pi.le_def, Pi.zero_apply, AddMonoidHom.mem_ker]
  constructor
  · intro h v hv hvB
    have hpn : (fun i ↦ max (v i) 0) = fun i ↦ max (-v i) 0 := by
      refine h ?_ ?_ ?_
      · grind [abs_le]
      · grind [abs_le]
      · rw [← sub_eq_zero, ← map_sub, ← hv]
        congr with i
        grind [Pi.sub_apply]
    funext i
    rw [Pi.zero_apply]
    grind [congr_fun hpn i]
  · intro h v₁ hv₁ v₂ hv₂ he
    rw [← sub_eq_zero]
    apply h
    · rw [map_sub, he, sub_self]
    · grind [abs_le, Pi.sub_apply]

/-- For a natural number `t`, a progression is `t`-proper if and only if its steps admit no nonzero
relation `v` with `|v i| ≤ t * P.bound i` for all `i`. -/
lemma isProper_natCast_iff_relations (t : ℕ) (P : GAP ι G) :
    P.IsProper (t : ℝ) ↔ ∀ v ∈ P.relations, (∀ i, |v i| ≤ t * P.bound i) → v = 0 := by
  rw [ConvexProgression.IsProper, P.body_eq, natCast_smul_Icc, setOf_mem_Icc_eq_image,
    ← (LinearEquiv.injective _).injOn.comp_iff]
  simp only [Function.comp_def, hom_equivFun_symm]
  exact AddMonoidHom.injOn_Icc_iff ..

/-- A translate of a progression is `t`-proper if and only if the progression is. -/
@[simp]
lemma isProper_vadd_iff (t : ℝ) (c : G) (P : GAP ι G) : (c +ᵥ P).IsProper t ↔ P.IsProper t :=
  .rfl

end GAP
