/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.ConvexProgression.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

import AddCombi.Mathlib.Algebra.Order.Module.Pointwise
import AddCombi.Mathlib.Order.Basic
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Generalized arithmetic progressions

A generalized arithmetic progression (GAP) in an abelian group `G` is a set of the form
`{a + ∑ i, w i • step i | 0 ≤ w ≤ bound}` for an origin `a`, steps `step : ι → G` and bounds
`bound : ι → ℕ` indexed by a finite type `ι`. It is the convex progression whose body is the box
`Set.Icc 0 bound` in `ι → ℝ` and whose lattice is `ι → ℤ`. It is `1`-proper when these sums are
distinct.

## Main definitions

* `GAP ι G`: a generalized arithmetic progression in `G` with steps indexed by `ι`, not necessarily
  proper.
* `GAP.stepsHom`: the homomorphism from `ι → ℤ` to `G` given by the steps of a GAP.
* `GAP.toConvexProgression`: the convex progression of a GAP, whose body is a box.
* `GAP.IsProper t`: the convex progression of the GAP is `t`-proper.
* `GAP.pointFinset`: the finset of points.
* `GAP.point`: the point with given coefficients.
* `GAP.size`: the number `∏ i, (P.bound i + 1)` of coefficient vectors.
* `GAP.concat`: the concatenation of two progressions, with steps indexed by `ι ⊕ κ`.
* `GAP.cons a P`: the progression `P` with the step `a` of length `2` added, with steps indexed by
  `Option ι`.
* `GAP.difference P`: the progression with the steps of `P`, the bound `2 • P.bound` and the origin
  `-∑ i, P.bound i • P.step i`.
* `GAP.relations`: the kernel of `P.stepsHom`.

## Main statements

* `GAP.mem_iff_exists_point`, `GAP.pointSet_eq_image` and `GAP.pointFinset_eq_image`: the points
  of `P` are the `P.point w` with `w ≤ P.bound`.
* `GAP.isProper_natCast_iff_card_eq_size`: for a natural number `t`, a GAP `P` is `t`-proper if and
  only if `t • P` has `(t • P).size` elements.
* `GAP.isProper_nsmul_iff`: the multiple `s • P` is `t`-proper if and only if `P` is `s * t`-proper.
* `GAP.mem_concat`, `GAP.pointSet_concat` and `GAP.pointFinset_concat`: the points of
  `GAP.concat P Q` are the sums of a point of `P` and a point of `Q`.
* `GAP.mem_succ_nsmul`, `GAP.pointSet_nsmul` and `GAP.pointFinset_nsmul`: the points of `t • P` are
  the sums of `t` points of `P`.
* `GAP.mem_vadd`, `GAP.pointSet_vadd` and `GAP.pointFinset_vadd`: the points of `c +ᵥ P` are the
  translates by `c` of the points of `P`.
* `GAP.mem_cons`, `GAP.pointSet_cons` and `GAP.pointFinset_cons`: the points of `GAP.cons a P` are
  `{0, a} + P`.
* `GAP.mem_difference`, `GAP.pointSet_difference` and `GAP.pointFinset_difference`: the points of
  `P.difference` are `P - P`.
* `GAP.isProper_natCast_iff_relations`: for a natural number `t`, a progression is `t`-proper if and
  only if no nonzero relation `v` has `|v i| ≤ t * P.bound i` for all `i`.

## Implementation notes

In `GAP.toConvexProgression`, the lattice `ι → ℤ` is `span ℤ (Set.range (Pi.basisFun ℝ ι))`, with
coordinates given by `((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun`.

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

/-- A generalized arithmetic progression. Its points are the `origin + ∑ i, w i • step i` with
`w ≤ bound`. -/
structure GAP (ι G : Type*) where
  /-- The base point. -/
  origin : G
  /-- The steps. -/
  step : ι → G
  /-- The largest coefficient of each step. The length of the step `i` is `bound i + 1`. -/
  bound : ι → ℕ

namespace GAP

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommGroup G]

/-- The homomorphism `(ι → ℤ) →+ G` that sends `v` to the integer linear combination
`∑ i, v i • P.step i` of the steps of `P`. -/
def stepsHom (P : GAP ι G) : (ι → ℤ) →+ G :=
  (Fintype.linearCombination ℤ P.step).toAddMonoidHom

lemma stepsHom_apply (P : GAP ι G) (v : ι → ℤ) : P.stepsHom v = ∑ i, v i • P.step i :=
  Fintype.linearCombination_apply ℤ P.step v

/-- The convex progression of a GAP. Its homomorphism is `P.stepsHom` in the integer coordinates of
the standard lattice and its body is the box `Set.Icc 0 P.bound`. -/
@[expose, simps]
noncomputable def toConvexProgression (P : GAP ι G) :
    ConvexProgression ℝ (span ℤ (Set.range (Pi.basisFun ℝ ι))) G where
  origin := P.origin
  hom := P.stepsHom.comp
    ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.toLinearMap.toAddMonoidHom
  body := Set.Icc 0 fun i ↦ (P.bound i : ℝ)
  convex_body := convex_Icc ..
  isCompact_body := isCompact_Icc
  zero_mem_body := Set.left_mem_Icc.2 fun _ ↦ Nat.cast_nonneg _

/-- The point `origin + ∑ i, w i • step i`. -/
@[expose]
def point (P : GAP ι G) (w : ι → ℕ) : G := P.origin + ∑ i, w i • P.step i

/-- The points of a progression are those of its convex progression. -/
instance : Membership G (GAP ι G) where
  mem P x := x ∈ P.toConvexProgression

/-- A GAP is `t`-proper if its convex progression is. -/
abbrev IsProper (t : ℝ) (P : GAP ι G) : Prop := P.toConvexProgression.IsProper t

/-- The number `∏ i, (P.bound i + 1)` of coefficient vectors `w ≤ P.bound` of a GAP. -/
@[expose]
def size (P : GAP ι G) : ℕ := ∏ i, (P.bound i + 1)

/-- The multiple `t • P` of a progression multiplies the origin and the bound by `t`, so that its
points are the sums of `t` points of `P`. -/
@[simps]
instance : SMul ℕ (GAP ι G) where
  smul t P := { P with origin := t • P.origin, bound := t • P.bound }

/-- The concatenation of two progressions adds the origins and concatenates the steps and the
bounds, so that its points are the sums of a point of `P` and a point of `Q`. -/
@[expose, simps]
def concat (P : GAP ι G) (Q : GAP κ G) : GAP (ι ⊕ κ) G where
  origin := P.origin + Q.origin
  step := Sum.elim P.step Q.step
  bound := Sum.elim P.bound Q.bound

/-- The translate `c +ᵥ P` of a progression adds `c` to the origin. -/
@[simps]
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
  obtain rfl | ht := t.eq_zero_or_pos
  · ext x
    simp [Set.zero_smul_set, Pi.le_def, ← Pi.zero_def]
  · simp [ht, Pi.smul_def]

@[simp]
lemma toConvexProgression_vadd (c : G) (P : GAP ι G) :
    (c +ᵥ P).toConvexProgression = c +ᵥ P.toConvexProgression := by
  rfl

/-! ### Points -/

@[simp]
lemma mem_toConvexProgression {P : GAP ι G} {x : G} : x ∈ P.toConvexProgression ↔ x ∈ P := .rfl

/-- The set of points of a GAP. -/
@[expose, coe]
def pointSet (P : GAP ι G) : Set G := {x | x ∈ P}

instance : CoeTC (GAP ι G) (Set G) := ⟨pointSet⟩

@[simp, norm_cast]
lemma mem_pointSet {P : GAP ι G} {x : G} : x ∈ (P : Set G) ↔ x ∈ P := .rfl

@[simp]
lemma pointSet_toConvexProgression (P : GAP ι G) : (P.toConvexProgression : Set G) = P := rfl

/-- The lattice points of the body of a GAP `P` are the points with integer coordinates `v` with
`0 ≤ v ≤ P.bound`. -/
private lemma coeffs_eq (P : GAP ι G) :
    P.toConvexProgression.coeffs =
      ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm '' Set.Icc 0 fun i ↦ (P.bound i : ℤ) := by
  rw [ConvexProgression.coeffs, toConvexProgression_body, setOf_mem_Icc_eq_image]

/-- The homomorphism of a GAP sends the lattice point with integer coordinates `v` to
`P.stepsHom v`. -/
private lemma hom_equivFun_symm (P : GAP ι G) (v : ι → ℤ) :
    P.toConvexProgression.hom (((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.symm v) =
      P.stepsHom v :=
  congrArg P.stepsHom (LinearEquiv.apply_symm_apply _ v)

/-- The points of a GAP are the `P.origin + P.stepsHom v` with integer coefficients
`0 ≤ v ≤ P.bound`. -/
private lemma mem_iff_exists_mem_Icc {P : GAP ι G} {x : G} :
    x ∈ P ↔ ∃ v ∈ Set.Icc 0 fun i ↦ (P.bound i : ℤ), P.origin + P.stepsHom v = x := by
  rw [← mem_toConvexProgression, ConvexProgression.mem_def, coeffs_eq, Set.exists_mem_image]
  simp only [hom_equivFun_symm, toConvexProgression_origin]

/-- The point of a GAP with prescribed coefficients, read through `GAP.stepsHom`. -/
lemma point_eq_stepsHom (P : GAP ι G) (w : ι → ℕ) :
    P.point w = P.origin + P.stepsHom fun i ↦ (w i : ℤ) := by
  simp [point, stepsHom_apply]

/-- The points of a progression are the `P.point w` with `w ≤ P.bound`. -/
lemma mem_iff_exists_point {P : GAP ι G} {x : G} : x ∈ P ↔ ∃ w ≤ P.bound, P.point w = x := by
  simp only [mem_iff_exists_mem_Icc, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨v, ⟨h₀, hv⟩, rfl⟩
    refine ⟨fun i ↦ (v i).toNat, fun i ↦ by grind [h₀ i, hv i], ?_⟩
    rw [point_eq_stepsHom]
    congr with i
    grind [h₀ i]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun i ↦ (w i : ℤ), ⟨fun i ↦ by simp, fun i ↦ by grind [hw i]⟩,
      (point_eq_stepsHom ..).symm⟩

lemma pointSet_eq_image (P : GAP ι G) : (P : Set G) = P.point '' Set.Iic P.bound := by
  ext
  simp [mem_iff_exists_point]

@[simp]
lemma origin_mem (P : GAP ι G) : P.origin ∈ P := P.toConvexProgression.origin_mem

/-! ### The finset of points and the size of a progression -/

/-- The body of a GAP `P` has `P.size` lattice points. -/
private lemma ncard_coeffs (P : GAP ι G) :
    P.toConvexProgression.coeffs.ncard = P.size := by
  classical
  rw [coeffs_eq, Set.ncard_image_of_injective _ (LinearEquiv.injective _), ← coe_Icc,
    Set.ncard_coe_finset]
  simp [size, Pi.card_Icc]

/-- The finset of points of a GAP: that of its convex progression. -/
noncomputable def pointFinset (P : GAP ι G) : Finset G := P.toConvexProgression.pointFinset

@[simp]
lemma coe_pointFinset (P : GAP ι G) : (P.pointFinset : Set G) = P :=
  P.toConvexProgression.coe_pointFinset

@[simp]
lemma mem_pointFinset {P : GAP ι G} {x : G} : x ∈ P.pointFinset ↔ x ∈ P :=
  P.toConvexProgression.mem_pointFinset

lemma point_mem_pointFinset {P : GAP ι G} {w : ι → ℕ} (hw : w ≤ P.bound) :
    P.point w ∈ P.pointFinset :=
  mem_pointFinset.2 <| mem_iff_exists_point.2 ⟨w, hw, rfl⟩

lemma pointFinset_eq_image [DecidableEq ι] [DecidableEq G] (P : GAP ι G) :
    P.pointFinset = (Iic P.bound).image P.point :=
  coe_injective <| by simp [pointSet_eq_image]

lemma card_pointFinset (P : GAP ι G) : #P.pointFinset = (P : Set G).ncard :=
  P.toConvexProgression.card_pointFinset

/-- A GAP `P` has at most `P.size` elements. -/
lemma card_pointFinset_le_size (P : GAP ι G) : #P.pointFinset ≤ P.size := by
  rw [card_pointFinset, ← ncard_coeffs]
  exact P.toConvexProgression.ncard_pointSet_le

/-! ### Concatenation -/

@[simp]
private lemma point_concat (P : GAP ι G) (Q : GAP κ G) (w : ι ⊕ κ → ℕ) :
    (concat P Q).point w = P.point (w ∘ .inl) + Q.point (w ∘ .inr) := by
  simp [point, add_add_add_comm]

/-- The points of `GAP.concat P Q` are the sums of a point of `P` and a point of `Q`. -/
lemma mem_concat {P : GAP ι G} {Q : GAP κ G} {x : G} :
    x ∈ concat P Q ↔ ∃ y ∈ P, ∃ z ∈ Q, y + z = x := by
  simp only [mem_iff_exists_point]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w ∘ .inl, fun i ↦ hw (.inl i), rfl⟩, _, ⟨w ∘ .inr, fun i ↦ hw (.inr i), rfl⟩,
      (point_concat ..).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨Sum.elim u v, Sum.elim_le_elim_iff.2 ⟨hu, hv⟩, by simp⟩

@[simp]
lemma pointSet_concat (P : GAP ι G) (Q : GAP κ G) : (concat P Q : Set G) = P + Q := by
  ext
  simp [mem_concat, Set.mem_add]

@[simp]
lemma pointFinset_concat [DecidableEq G] (P : GAP ι G) (Q : GAP κ G) :
    (concat P Q).pointFinset = P.pointFinset + Q.pointFinset :=
  coe_injective <| by simp

@[simp]
lemma size_concat (P : GAP ι G) (Q : GAP κ G) : (concat P Q).size = P.size * Q.size := by
  simp [size, Fintype.prod_sum_type]

/-! ### Multiples -/

private lemma mem_nsmul {t : ℕ} {P : GAP ι G} {x : G} :
    x ∈ t • P ↔ ∃ w ≤ t • P.bound, t • P.origin + ∑ i, w i • P.step i = x :=
  mem_iff_exists_point

@[simp]
lemma mem_zero_nsmul {P : GAP ι G} {x : G} : x ∈ 0 • P ↔ x = 0 := by
  simp [mem_nsmul, eq_comm]

lemma pointSet_zero_nsmul (P : GAP ι G) : ((0 • P : GAP ι G) : Set G) = 0 := by
  ext
  simp

/-- The points of `(t + 1) • P` are the sums of a point of `t • P` and a point of `P`. -/
lemma mem_succ_nsmul {t : ℕ} {P : GAP ι G} {x : G} :
    x ∈ (t + 1) • P ↔ ∃ y ∈ t • P, ∃ z ∈ P, y + z = x := by
  simp only [mem_nsmul]
  simp only [mem_iff_exists_point, point]
  constructor
  · rintro ⟨w, hw : ∀ i, w i ≤ (t + 1) * P.bound i, rfl⟩
    refine ⟨_, ⟨fun i ↦ min (w i) (t * P.bound i), fun i ↦ min_le_right _ _, rfl⟩, _,
      ⟨fun i ↦ w i - min (w i) (t * P.bound i), fun i ↦ by grind [hw i], rfl⟩, ?_⟩
    rw [add_add_add_comm, ← succ_nsmul, ← sum_add_distrib]
    simp [← add_nsmul, Nat.add_sub_cancel' (min_le_left _ _)]
  · rintro ⟨_, ⟨u, hu : ∀ i, u i ≤ t * P.bound i, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u + v, fun i ↦ (by grind [Pi.add_apply, hu i, hv i] : _ ≤ (t + 1) * P.bound i), ?_⟩
    simp [succ_nsmul, add_nsmul, sum_add_distrib, add_add_add_comm]

lemma pointSet_succ_nsmul (t : ℕ) (P : GAP ι G) :
    (((t + 1) • P : GAP ι G) : Set G) = (t • P : GAP ι G) + P := by
  ext
  simp [mem_succ_nsmul, Set.mem_add]

@[simp, norm_cast]
lemma pointSet_nsmul (t : ℕ) (P : GAP ι G) : ((t • P : GAP ι G) : Set G) = t • (P : Set G) := by
  induction t with
  | zero => simp [pointSet_zero_nsmul]
  | succ t ih => rw [pointSet_succ_nsmul, ih, succ_nsmul]

@[simp]
lemma pointFinset_nsmul [DecidableEq G] (t : ℕ) (P : GAP ι G) :
    (t • P).pointFinset = t • P.pointFinset :=
  coe_injective <| by simp

/-! ### Translates -/

/-- The points of `c +ᵥ P` are the translates by `c` of the points of `P`. -/
lemma mem_vadd {c x : G} {P : GAP ι G} : x ∈ c +ᵥ P ↔ ∃ y ∈ P, c + y = x :=
  P.toConvexProgression.mem_vadd

@[simp, norm_cast]
lemma pointSet_vadd (c : G) (P : GAP ι G) : ((c +ᵥ P : GAP ι G) : Set G) = c +ᵥ (P : Set G) :=
  P.toConvexProgression.pointSet_vadd c

@[simp]
lemma pointFinset_vadd [DecidableEq G] (c : G) (P : GAP ι G) :
    (c +ᵥ P).pointFinset = c +ᵥ P.pointFinset :=
  P.toConvexProgression.pointFinset_vadd c

/-! ### Progressions of subset sums -/

/-- The progression `P` with the step `a` of length `2` added at the index `none`. Its points are
`{0, a} + P`. -/
@[expose, simps]
def cons (a : G) (P : GAP ι G) : GAP (Option ι) G where
  origin := P.origin
  step o := o.elim a P.step
  bound o := o.elim 1 P.bound

@[simp]
private lemma point_cons (a : G) (P : GAP ι G) (w : Option ι → ℕ) :
    (cons a P).point w = w none • a + P.point (w ∘ some) := by
  simp [point, add_left_comm]

/-- The points of `GAP.cons a P` are the points of `P` and their translates by `a`. -/
lemma mem_cons {a x : G} {P : GAP ι G} : x ∈ cons a P ↔ x ∈ P ∨ ∃ y ∈ P, a + y = x := by
  simp only [mem_iff_exists_point]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 (hw none)
    · left
      exact ⟨w ∘ some, fun i ↦ hw (some i), by simp [h]⟩
    · right
      exact ⟨_, ⟨w ∘ some, fun i ↦ hw (some i), rfl⟩, by simp [h]⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact ⟨fun o ↦ o.elim 0 w, Option.elim_le_elim_iff.2 ⟨zero_le_one, hw⟩,
        by simp [Function.comp_def]⟩
    · exact ⟨fun o ↦ o.elim 1 w, Option.elim_le_elim_iff.2 ⟨le_rfl, hw⟩,
        by simp [Function.comp_def]⟩

@[simp]
lemma pointSet_cons (a : G) (P : GAP ι G) : (cons a P : Set G) = {0, a} + P := by
  ext
  simp [mem_cons, Set.mem_add]

@[simp]
lemma pointFinset_cons [DecidableEq G] (a : G) (P : GAP ι G) :
    (cons a P).pointFinset = {0, a} + P.pointFinset :=
  coe_injective <| by simp

omit [AddCommGroup G] in
@[simp]
lemma size_cons (a : G) (P : GAP ι G) : (cons a P).size = 2 * P.size := by
  simp [size, Fintype.prod_option]

/-! ### The progression of differences -/

/-- The progression with the steps of `P`, the bound `2 • P.bound` and the origin
`-∑ i, P.bound i • P.step i`. Its points are `P - P`. -/
@[expose, simps]
def difference (P : GAP ι G) : GAP ι G where
  origin := -∑ i, P.bound i • P.step i
  step := P.step
  bound := 2 • P.bound

/-- The point of `P.difference` with coefficients `w` is the difference of the points of `P` with
coefficients `u` and `v` when `w + v = u + P.bound`. -/
private lemma point_difference_eq_sub (P : GAP ι G) {u v w : ι → ℕ}
    (h : ∀ i, w i + v i = u i + P.bound i) : P.difference.point w = P.point u - P.point v := by
  simp only [point, difference_origin, difference_step]
  rw [add_sub_add_left_eq_sub, neg_add_eq_sub, sub_eq_sub_iff_add_eq_add]
  simp only [← sum_add_distrib, ← add_nsmul, h]

/-- The points of `P.difference` are the differences of two points of `P`. -/
lemma mem_difference {P : GAP ι G} {x : G} :
    x ∈ P.difference ↔ ∃ y ∈ P, ∃ z ∈ P, y - z = x := by
  simp only [mem_iff_exists_point]
  constructor
  · rintro ⟨w, hw : ∀ i, w i ≤ 2 * P.bound i, rfl⟩
    refine ⟨_, ⟨fun i ↦ min (w i) (P.bound i), fun i ↦ min_le_right _ _, rfl⟩, _,
      ⟨fun i ↦ P.bound i + min (w i) (P.bound i) - w i, fun i ↦ by grind, rfl⟩,
      (point_difference_eq_sub P fun i ↦ by grind [hw i]).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u + (P.bound - v),
      fun i ↦ (by grind [Pi.add_apply, Pi.sub_apply, hu i, hv i] : _ ≤ 2 * P.bound i),
      point_difference_eq_sub P fun i ↦ by grind [Pi.add_apply, Pi.sub_apply, hv i]⟩

@[simp]
lemma pointSet_difference (P : GAP ι G) : (P.difference : Set G) = P - P := by
  ext
  simp [mem_difference, Set.mem_sub]

@[simp]
lemma pointFinset_difference [DecidableEq G] (P : GAP ι G) :
    P.difference.pointFinset = P.pointFinset - P.pointFinset :=
  coe_injective <| by simp

lemma size_difference_le (P : GAP ι G) : P.difference.size ≤ 2 ^ Fintype.card ι * P.size := by
  simp only [size, difference_bound, Pi.smul_apply, smul_eq_mul]
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  gcongr
  simp [mul_add]

/-! ### Properness and the lattice of relations -/

/-- The multiple `s • P` is `t`-proper if and only if `P` is `s * t`-proper. For `s = 2` and
`t = 1` this says that `2 • P` is `1`-proper, as in the condition `F₂` of Bilu and in Tao and Vu. -/
@[simp]
lemma isProper_nsmul_iff (s : ℕ) (t : ℝ) (P : GAP ι G) :
    (s • P).IsProper t ↔ P.IsProper (s * t) := by
  unfold IsProper ConvexProgression.IsProper
  rw [P.toConvexProgression_body, mul_comm, mul_smul, natCast_smul_Icc]
  rfl

/-- For a natural number `t`, a GAP `P` is `t`-proper if and only if `t • P` has `(t • P).size`
elements. -/
lemma isProper_natCast_iff_card_eq_size (t : ℕ) (P : GAP ι G) :
    P.IsProper (t : ℝ) ↔ #(t • P).pointFinset = (t • P).size := by
  rw [← mul_one (t : ℝ), ← isProper_nsmul_iff, card_pointFinset, ← ncard_coeffs]
  exact (t • P).toConvexProgression.isProper_one_iff_ncard

/-- The lattice of relations among the steps of a GAP: the kernel of `P.stepsHom`, that is, the
integer vectors `v` with `∑ i, v i • P.step i = 0`. -/
@[expose]
def relations (P : GAP ι G) : AddSubgroup (ι → ℤ) := P.stepsHom.ker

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
  rw [IsProper, ConvexProgression.IsProper, toConvexProgression_body, natCast_smul_Icc,
    setOf_mem_Icc_eq_image, ← (LinearEquiv.injective _).injOn.comp_iff]
  simp only [Function.comp_def, hom_equivFun_symm]
  exact AddMonoidHom.injOn_Icc_iff ..

/-- A translate of a progression is `t`-proper if and only if the progression is. -/
@[simp]
lemma isProper_vadd_iff {t : ℝ} {c : G} {P : GAP ι G} : (c +ᵥ P).IsProper t ↔ P.IsProper t :=
  P.toConvexProgression.isProper_vadd_iff t c

end GAP
