/-
Copyright (c) 2021 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Content

/-!
# The degree of rational functions

## Main definitions
We define the degree of a rational function, with values in `ℤ`:
- `intDegree` is the degree of a rational function, defined as the difference between the
  `natDegree` of its numerator and the `natDegree` of its denominator. In particular,
  `intDegree 0 = 0`.

We also define a size measure with values in `ℕ`:
- `RatFunc.natDegree` is the maximum of the `natDegree`s of the numerator and denominator of the
  reduced representation. It is subadditive and submultiplicative, and invariant under inversion.
-/

@[expose] public section


noncomputable section

universe u

variable {K : Type u}

namespace RatFunc

section IntDegree

open Polynomial

variable [Field K]

/-- `intDegree x` is the degree of the rational function `x`, defined as the difference between
the `natDegree` of its numerator and the `natDegree` of its denominator. In particular,
`intDegree 0 = 0`. -/
def intDegree (x : K⟮X⟯) : ℤ :=
  natDegree x.num - natDegree x.denom

@[simp]
theorem intDegree_zero : intDegree (0 : K⟮X⟯) = 0 := by
  rw [intDegree, num_zero, natDegree_zero, denom_zero, natDegree_one, sub_self]

@[simp]
theorem intDegree_one : intDegree (1 : K⟮X⟯) = 0 := by
  rw [intDegree, num_one, denom_one, sub_self]

@[simp]
theorem intDegree_C (k : K) : intDegree (C k) = 0 := by
  rw [intDegree, num_C, natDegree_C, denom_C, natDegree_one, sub_self]

@[simp]
theorem intDegree_X : intDegree (X : K⟮X⟯) = 1 := by
  rw [intDegree, num_X, Polynomial.natDegree_X, denom_X, Polynomial.natDegree_one,
    Int.ofNat_one, Int.ofNat_zero, sub_zero]

@[simp]
theorem intDegree_polynomial {p : K[X]} :
    intDegree (algebraMap K[X] K⟮X⟯ p) = natDegree p := by
  rw [intDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.natDegree_one,
    Int.ofNat_zero, sub_zero]

theorem intDegree_mul {x y : K⟮X⟯} (hx : x ≠ 0) (hy : y ≠ 0) :
    intDegree (x * y) = intDegree x + intDegree y := by
  simp only [intDegree, add_sub, sub_add, sub_sub_eq_add_sub, sub_sub, sub_eq_sub_iff_add_eq_add]
  norm_cast
  rw [← Polynomial.natDegree_mul x.denom_ne_zero y.denom_ne_zero, ←
    Polynomial.natDegree_mul (RatFunc.num_ne_zero (mul_ne_zero hx hy))
      (mul_ne_zero x.denom_ne_zero y.denom_ne_zero),
    ← Polynomial.natDegree_mul (RatFunc.num_ne_zero hx) (RatFunc.num_ne_zero hy), ←
    Polynomial.natDegree_mul (mul_ne_zero (RatFunc.num_ne_zero hx) (RatFunc.num_ne_zero hy))
      (x * y).denom_ne_zero,
    RatFunc.num_denom_mul]

@[simp]
theorem intDegree_inv (x : K⟮X⟯) : intDegree (x⁻¹) = - intDegree x := by
  by_cases hx : x = 0 <;> simp [hx, eq_neg_iff_add_eq_zero, ← intDegree_mul (inv_ne_zero hx) hx]

lemma intDegree_div {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).intDegree = x.intDegree - y.intDegree := by
  rw [div_eq_mul_inv, intDegree_mul, intDegree_inv, ← sub_eq_add_neg] <;> grind

@[simp]
theorem intDegree_neg (x : K⟮X⟯) : intDegree (-x) = intDegree x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · rw [intDegree, intDegree, ← natDegree_neg x.num]
    exact
      natDegree_sub_eq_of_prod_eq (num_ne_zero (neg_ne_zero.mpr hx)) (denom_ne_zero (-x))
        (neg_ne_zero.mpr (num_ne_zero hx)) (denom_ne_zero x) (num_denom_neg x)

theorem intDegree_add {x y : K⟮X⟯} (hxy : x + y ≠ 0) :
    (x + y).intDegree =
      (x.num * y.denom + x.denom * y.num).natDegree - (x.denom * y.denom).natDegree :=
  natDegree_sub_eq_of_prod_eq (num_ne_zero hxy) (x + y).denom_ne_zero
    (num_mul_denom_add_denom_mul_num_ne_zero hxy) (mul_ne_zero x.denom_ne_zero y.denom_ne_zero)
    (num_denom_add x y)

theorem natDegree_num_mul_right_sub_natDegree_denom_mul_left_eq_intDegree {x : K⟮X⟯}
    (hx : x ≠ 0) {s : K[X]} (hs : s ≠ 0) :
    ((x.num * s).natDegree : ℤ) - (s * x.denom).natDegree = x.intDegree := by
  apply natDegree_sub_eq_of_prod_eq (mul_ne_zero (num_ne_zero hx) hs)
    (mul_ne_zero hs x.denom_ne_zero) (num_ne_zero hx) x.denom_ne_zero
  rw [mul_assoc]

theorem intDegree_add_le {x y : K⟮X⟯} (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    intDegree (x + y) ≤ max (intDegree x) (intDegree y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [intDegree_add hxy, ←
    natDegree_num_mul_right_sub_natDegree_denom_mul_left_eq_intDegree hx y.denom_ne_zero,
    mul_comm y.denom, ←
    natDegree_num_mul_right_sub_natDegree_denom_mul_left_eq_intDegree hy x.denom_ne_zero,
    le_max_iff, sub_le_sub_iff_right, Int.ofNat_le, sub_le_sub_iff_right, Int.ofNat_le, ←
    le_max_iff, mul_comm y.num]
  exact natDegree_add_le _ _

/-- `intDegree` is additive under powers of a nonzero base:
`intDegree (x ^ n) = n * intDegree x`. -/
theorem intDegree_pow {x : K⟮X⟯} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hxk : x ^ k ≠ 0 := pow_ne_zero k hx
    rw [pow_succ, intDegree_mul hxk hx, ih]
    push_cast
    ring

end IntDegree


section NatDegree

open Polynomial

variable [Field K]

/-- `natDegree x` is the degree of the reduced representation of the rational function `x`:
the maximum of the `natDegree`s of its numerator and denominator. For nonconstant `x` this is
the degree of `x` as a morphism of the projective line; on polynomials it agrees with
`Polynomial.natDegree`. It measures the size of the reduced representation, in contrast to
`RatFunc.intDegree`, which is the multiplicative degree. -/
def natDegree (x : K⟮X⟯) : ℕ := max x.num.natDegree x.denom.natDegree

theorem natDegree_num_le (x : K⟮X⟯) : x.num.natDegree ≤ x.natDegree := le_max_left _ _

theorem natDegree_denom_le (x : K⟮X⟯) : x.denom.natDegree ≤ x.natDegree := le_max_right _ _

@[simp]
theorem natDegree_zero : natDegree (0 : K⟮X⟯) = 0 := by
  simp [natDegree, num_zero, denom_zero]

@[simp]
theorem natDegree_one : natDegree (1 : K⟮X⟯) = 0 := by
  simp [natDegree, num_one, denom_one]

@[simp]
theorem natDegree_C (c : K) : natDegree (RatFunc.C c) = 0 := by
  rw [natDegree, num_C, denom_C, Polynomial.natDegree_C, Polynomial.natDegree_one, max_self]

/-- Submultiplicativity of `RatFunc.natDegree`: `natDegree (x * y) ≤ natDegree x + natDegree y`. -/
theorem natDegree_mul_le (x y : K⟮X⟯) : natDegree (x * y) ≤ natDegree x + natDegree y := by
  rw [natDegree, max_le_iff]
  constructor
  · -- numerator side: `num (x * y) ∣ num x * num y`
    have hdvd : (x * y).num ∣ x.num * y.num := num_mul_dvd x y
    by_cases hxy : x * y = 0
    · simp [hxy]
    · have hne : x.num * y.num ≠ 0 := by
        have hx : x ≠ 0 := left_ne_zero_of_mul hxy
        have hy : y ≠ 0 := right_ne_zero_of_mul hxy
        exact mul_ne_zero (num_ne_zero hx) (num_ne_zero hy)
      calc (x * y).num.natDegree ≤ (x.num * y.num).natDegree :=
              Polynomial.natDegree_le_of_dvd hdvd hne
        _ ≤ x.num.natDegree + y.num.natDegree := Polynomial.natDegree_mul_le
        _ ≤ natDegree x + natDegree y :=
              Nat.add_le_add (natDegree_num_le x) (natDegree_num_le y)
  · -- denominator side: `denom (x * y) ∣ denom x * denom y`, RHS always nonzero
    have hdvd : (x * y).denom ∣ x.denom * y.denom := denom_mul_dvd x y
    have hne : x.denom * y.denom ≠ 0 := mul_ne_zero (denom_ne_zero x) (denom_ne_zero y)
    calc (x * y).denom.natDegree ≤ (x.denom * y.denom).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hne
      _ ≤ x.denom.natDegree + y.denom.natDegree := Polynomial.natDegree_mul_le
      _ ≤ natDegree x + natDegree y :=
            Nat.add_le_add (natDegree_denom_le x) (natDegree_denom_le y)

/-- The common-denominator identity: writing `x` and `y` over their reduced denominators and
combining the fractions, `x + y` equals
`(x.num * y.denom + x.denom * y.num) / (x.denom * y.denom)` as images of polynomials. -/
theorem add_eq_combined_div (x y : K⟮X⟯) :
    x + y
      = algebraMap K[X] K⟮X⟯ (x.num * y.denom + x.denom * y.num)
          / algebraMap K[X] K⟮X⟯ (x.denom * y.denom) := by
  conv_lhs => rw [← num_div_denom x, ← num_div_denom y]
  rw [div_add_div _ _ (algebraMap_ne_zero (denom_ne_zero x))
        (algebraMap_ne_zero (denom_ne_zero y)),
    map_add, map_mul, map_mul, map_mul]

/-- The numerator of a sum divides the combined numerator
`x.num * y.denom + x.denom * y.num`, provided the latter is nonzero. This is the additive
analogue of `RatFunc.num_mul_dvd`. -/
theorem num_add_dvd {x y : K⟮X⟯} (hp : x.num * y.denom + x.denom * y.num ≠ 0) :
    (x + y).num ∣ x.num * y.denom + x.denom * y.num := by
  rw [num_dvd hp]
  exact ⟨x.denom * y.denom, mul_ne_zero (denom_ne_zero x) (denom_ne_zero y),
    add_eq_combined_div x y⟩

/-- Subadditivity of `RatFunc.natDegree`: `natDegree (x + y) ≤ natDegree x + natDegree y`. -/
theorem natDegree_add_le (x y : K⟮X⟯) : natDegree (x + y) ≤ natDegree x + natDegree y := by
  by_cases hxy : x + y = 0
  · simp [hxy]
  rw [natDegree, max_le_iff]
  -- A uniform bound on both `x.num * y.denom` and `x.denom * y.num`.
  have hbound₁ : (x.num * y.denom).natDegree ≤ natDegree x + natDegree y :=
    le_trans Polynomial.natDegree_mul_le
      (Nat.add_le_add (natDegree_num_le x) (natDegree_denom_le y))
  have hbound₂ : (x.denom * y.num).natDegree ≤ natDegree x + natDegree y :=
    le_trans Polynomial.natDegree_mul_le
      (Nat.add_le_add (natDegree_denom_le x) (natDegree_num_le y))
  constructor
  · -- numerator side
    have hp : x.num * y.denom + x.denom * y.num ≠ 0 :=
      num_mul_denom_add_denom_mul_num_ne_zero hxy
    calc (x + y).num.natDegree
          ≤ (x.num * y.denom + x.denom * y.num).natDegree :=
            Polynomial.natDegree_le_of_dvd (num_add_dvd hp) hp
      _ ≤ max (x.num * y.denom).natDegree (x.denom * y.num).natDegree :=
            Polynomial.natDegree_add_le _ _
      _ ≤ natDegree x + natDegree y := max_le hbound₁ hbound₂
  · -- denominator side: `denom (x + y) ∣ denom x * denom y`
    have hne : x.denom * y.denom ≠ 0 := mul_ne_zero (denom_ne_zero x) (denom_ne_zero y)
    calc (x + y).denom.natDegree ≤ (x.denom * y.denom).natDegree :=
            Polynomial.natDegree_le_of_dvd (denom_add_dvd x y) hne
      _ ≤ x.denom.natDegree + y.denom.natDegree := Polynomial.natDegree_mul_le
      _ ≤ natDegree x + natDegree y :=
            Nat.add_le_add (natDegree_denom_le x) (natDegree_denom_le y)

/-- `RatFunc.natDegree` is invariant under inversion: inversion swaps numerator and
denominator up to a unit, and associated polynomials have equal `natDegree`. -/
@[simp]
theorem natDegree_inv (x : K⟮X⟯) : natDegree x⁻¹ = natDegree x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : (x⁻¹).num.natDegree = x.denom.natDegree :=
      Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated (associated_num_inv hx))
    have h2 : (x⁻¹).denom.natDegree = x.num.natDegree :=
      Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated (associated_denom_inv hx))
    rw [natDegree, natDegree, h1, h2, max_comm]

/-- Powers grow `RatFunc.natDegree` at most linearly: `natDegree (x ^ n) ≤ n * natDegree x`. -/
theorem natDegree_pow_le (x : K⟮X⟯) (n : ℕ) : natDegree (x ^ n) ≤ n * natDegree x := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc natDegree (x ^ (k + 1)) = natDegree (x ^ k * x) := by rw [pow_succ]
      _ ≤ natDegree (x ^ k) + natDegree x := natDegree_mul_le _ _
      _ ≤ k * natDegree x + natDegree x := Nat.add_le_add_right ih _
      _ = (k + 1) * natDegree x := by ring

/-- Integer powers grow `RatFunc.natDegree` linearly in `|n|`:
`natDegree (x ^ n) ≤ n.natAbs * natDegree x`. -/
theorem natDegree_zpow_le (x : K⟮X⟯) (n : ℤ) : natDegree (x ^ n) ≤ n.natAbs * natDegree x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Int.natAbs_natCast]
    exact natDegree_pow_le x m
  · rw [zpow_neg, zpow_natCast, natDegree_inv, Int.natAbs_neg, Int.natAbs_natCast]
    exact natDegree_pow_le x m

end NatDegree

end RatFunc
