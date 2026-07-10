/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Orthogonality of the odd powers of a primitive root of unity

Let `ζ` be a primitive `2 * m`-th root of unity in a field `F`. The *odd characters* are the
maps `j ↦ ζ ^ ((2 * i + 1) * j)` for `i < m`; over `ℚ(ζ)` with `2 * m` a power of two these
are exactly the `φ(2 * m) = m` embeddings into `ℂ`, since `(ℤ/2m)ˣ` consists of the odd
residues.

* `IsPrimitiveRoot.sum_odd_pow_mul_inv_pow`: the orthogonality relation — for `j, j' < m`,
  the character sum `∑ i < m, ζ ^ ((2 * i + 1) * j) * ζ ^ (-(2 * i + 1) * j')` is `m` on the
  diagonal `j = j'` and `0` off it. The engine is the geometric-sum formula applied to
  `ζ ^ (2 * δ)` for `δ = j - j'`: primitivity gives `ζ ^ (2 * δ) ≠ 1` while
  `(ζ ^ (2 * δ)) ^ m = 1`.
* `IsPrimitiveRoot.parseval_odd_pow`: the resulting Parseval identity — for coefficients `c`,
  summing `(∑ j, c j * w ^ j) * (∑ j, c j * w⁻¹ ^ j)` over the odd powers `w = ζ ^ (2 * i + 1)`
  gives `m * ∑ j, c j ^ 2`. Over `ℂ`, since conjugation inverts a root of unity, this reads
  `∑ i ∈ (ℤ/2m)ˣ, ‖σ_i α‖² = m * ∑ j, c j ^ 2` for `α = ∑ j, c j * ζ ^ j`.

Everything is elementary field algebra — no number-field or `ℂ`-specific machinery.
-/

public section

namespace IsPrimitiveRoot

open Finset

variable {F : Type*} [Field F]

/-- **Orthogonality of odd powers** of a primitive `2 * m`-th root of unity: for
`j, j' < m`, the character sum `∑ i < m, (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j'`
is `m` on the diagonal `j = j'` and `0` off it. -/
lemma sum_odd_pow_mul_inv_pow {m : ℕ} (hm : 0 < m) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * m)) {j j' : ℕ} (hj : j < m) (hj' : j' < m) :
    ∑ i ∈ range m, (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j' =
      if j = j' then (m : F) else 0 := by
  have h2m : 2 * m ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero h2m
  by_cases h : j = j'
  · -- diagonal: every term is `1`
    subst h
    have hone : ∀ i ∈ range m, (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j = 1 := by
      intro i _
      rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hζ0), one_pow]
    rw [sum_congr rfl hone, sum_const, card_range, if_pos rfl]
    simp
  · -- off-diagonal: factor as `ζ ^ δ * ∑ (ζ ^ (2 * δ)) ^ i` and kill the geometric sum
    rw [if_neg h]
    set δ : ℤ := (j : ℤ) - (j' : ℤ) with hδdef
    have hδ0 : δ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hterm : ∀ i ∈ range m,
        (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j' =
          ζ ^ δ * (ζ ^ (2 * δ)) ^ i := by
      intro i _
      have hb0 : (ζ : F) ^ (2 * i + 1) ≠ 0 := pow_ne_zero _ hζ0
      rw [inv_pow, ← zpow_natCast (ζ ^ (2 * i + 1)) j, ← zpow_natCast (ζ ^ (2 * i + 1)) j',
        ← zpow_neg, ← zpow_add₀ hb0, ← zpow_natCast ζ (2 * i + 1), ← zpow_mul,
        ← zpow_natCast (ζ ^ (2 * δ)) i, ← zpow_mul, ← zpow_add₀ hζ0]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hx1 : ζ ^ (2 * δ) ≠ 1 := by
      intro hcontra
      rw [hζ.zpow_eq_one_iff_dvd] at hcontra
      have h2 : (2 : ℤ) * (m : ℤ) ∣ 2 * δ := by push_cast at hcontra ⊢; exact hcontra
      have hdvd : (m : ℤ) ∣ δ := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2
      have hle : (m : ℤ) ≤ |δ| := Int.le_of_dvd (abs_pos.mpr hδ0) ((dvd_abs _ _).mpr hdvd)
      have habs : |δ| < (m : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      exact absurd hle (not_le.mpr habs)
    have hxm : (ζ ^ (2 * δ)) ^ m = 1 := by
      rw [← zpow_natCast (ζ ^ (2 * δ)) m, ← zpow_mul]
      have hexp : 2 * δ * (m : ℤ) = ((2 * m : ℕ) : ℤ) * δ := by push_cast; ring
      rw [hexp, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq hx1, hxm, sub_self, zero_div, mul_zero]

/-- **Parseval over the odd characters.** For a primitive `2 * m`-th root of unity `ζ` and
coefficients `c`, summing `(∑ j, c j * w ^ j) * (∑ j, c j * (w⁻¹) ^ j)` over the odd powers
`w = ζ ^ (2 * i + 1)` gives `m * ∑ j, c j ^ 2`. -/
theorem parseval_odd_pow {m : ℕ} (hm : 0 < m) {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * m)) (c : ℕ → F) :
    ∑ i ∈ range m,
      (∑ j ∈ range m, c j * (ζ ^ (2 * i + 1)) ^ j) *
        (∑ j ∈ range m, c j * ((ζ ^ (2 * i + 1))⁻¹) ^ j) =
      (m : F) * ∑ j ∈ range m, c j ^ 2 := by
  have expand : ∀ i ∈ range m,
      (∑ j ∈ range m, c j * (ζ ^ (2 * i + 1)) ^ j) *
        (∑ j ∈ range m, c j * ((ζ ^ (2 * i + 1))⁻¹) ^ j) =
      ∑ j ∈ range m, ∑ j' ∈ range m,
        c j * c j' * ((ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j') := by
    intro i _
    rw [sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
  rw [sum_congr rfl expand, sum_comm]
  have swap_inner : ∀ j ∈ range m,
      ∑ i ∈ range m, ∑ j' ∈ range m,
        c j * c j' * ((ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j') =
      ∑ j' ∈ range m, c j * c j' *
        (∑ i ∈ range m, (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j') := by
    intro j _
    rw [sum_comm]
    exact sum_congr rfl fun j' _ => by rw [← mul_sum]
  rw [sum_congr rfl swap_inner]
  have ortho : ∀ j ∈ range m, ∀ j' ∈ range m,
      c j * c j' * (∑ i ∈ range m, (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j') =
      c j * c j' * (if j = j' then (m : F) else 0) := by
    intro j hj j' hj'
    rw [sum_odd_pow_mul_inv_pow hm hζ (mem_range.mp hj) (mem_range.mp hj')]
  have diag : ∀ j ∈ range m,
      ∑ j' ∈ range m, c j * c j' * (if j = j' then (m : F) else 0) =
        c j ^ 2 * m := by
    intro j hj
    rw [sum_eq_single j (fun j' _ hne => by rw [if_neg (fun hh => hne hh.symm), mul_zero])
      (fun habs => absurd hj habs)]
    rw [if_pos rfl]; ring
  calc ∑ j ∈ range m, ∑ j' ∈ range m, c j * c j' *
        (∑ i ∈ range m, (ζ ^ (2 * i + 1)) ^ j * ((ζ ^ (2 * i + 1))⁻¹) ^ j')
      = ∑ j ∈ range m, ∑ j' ∈ range m, c j * c j' * (if j = j' then (m : F) else 0) :=
        sum_congr rfl fun j hj => sum_congr rfl fun j' hj' => ortho j hj j' hj'
    _ = ∑ j ∈ range m, c j ^ 2 * m := sum_congr rfl diag
    _ = (m : F) * ∑ j ∈ range m, c j ^ 2 := by rw [← sum_mul, mul_comm]

end IsPrimitiveRoot
