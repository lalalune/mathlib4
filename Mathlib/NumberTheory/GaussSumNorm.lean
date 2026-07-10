/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.GaussSum

/-!
# The norm of a Gauss sum over a finite field

`gaussSum_mul_gaussSum_eq_card` and `star_gaussSum_eq` combine into the classical magnitude
statement for complex-valued Gauss sums: for a nontrivial multiplicative character `χ` and a
primitive additive character `ψ` on a finite field `F`,

  `‖gaussSum χ ψ‖ = √(#F)`.

## Main results

* `norm_gaussSum_sq_eq_card`: `‖gaussSum χ ψ‖ ^ 2 = #F`.
* `norm_gaussSum_eq_sqrt_card`: `‖gaussSum χ ψ‖ = √(#F)`.
-/

public section

variable {F : Type*} [Field F] [Fintype F]

/-- The squared norm of the Gauss sum of a nontrivial multiplicative character
`χ : MulChar F ℂ` and a primitive additive character `ψ` on a finite field `F` is the
cardinality of `F`. -/
theorem norm_gaussSum_sq_eq_card {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) := by
  have h : gaussSum χ ψ * (starRingEnd ℂ) (gaussSum χ ψ) = (Fintype.card F : ℂ) := by
    rw [starRingEnd_apply, star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [Complex.mul_conj'] at h
  exact_mod_cast h

/-- **The Gauss sum magnitude.** For a nontrivial multiplicative character `χ : MulChar F ℂ`
and a primitive additive character `ψ` on a finite field `F`,
`‖gaussSum χ ψ‖ = √(#F)`. -/
theorem norm_gaussSum_eq_sqrt_card {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F) := by
  rw [← norm_gaussSum_sq_eq_card hχ hψ, Real.sqrt_sq (norm_nonneg _)]
