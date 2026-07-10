/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Markov and Chebyshev tail bounds

Counting forms of the Markov and Chebyshev inequalities over a `Finset`, together with the
raw-moment variance identity:

* `Finset.card_filter_le_mul_le_sum` / `Finset.card_filter_le_le_sum_div` (Markov): for
  nonnegative `f`, the level set `{i ∈ s | a ≤ f i}` has at most `(∑ i ∈ s, f i) / a`
  elements.
* `Finset.card_filter_le_abs_sub_le_sum_sq_div` (Chebyshev): the deviation level set
  `{i ∈ s | a ≤ |f i - μ|}` has at most `(∑ i ∈ s, (f i - μ) ^ 2) / a ^ 2` elements.
* `Finset.sum_sub_mean_sq`: the sum of squared deviations from the mean equals
  `∑ f ^ 2 - (∑ f) ^ 2 / #s`, expressing the Chebyshev numerator through the raw first and
  second moments.

In probabilistic terms (uniform law on `s`) these read `Pr[f ≥ a] ≤ E[f] / a` and
`Pr[|f - E[f]| ≥ a] ≤ Var[f] / a²`. For the measure-theoretic versions see
`MeasureTheory.mul_meas_ge_le_lintegral` and `ProbabilityTheory.meas_ge_le_variance_div_sq`.
-/

public section

namespace Finset

variable {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {s : Finset ι}

/-- **Markov's inequality, counting form.** For `f` nonnegative on `s`, the level set
`{i ∈ s | a ≤ f i}` satisfies `#{i ∈ s | a ≤ f i} * a ≤ ∑ i ∈ s, f i`. -/
theorem card_filter_le_mul_le_sum (f : ι → 𝕜) (a : 𝕜) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (#{i ∈ s | a ≤ f i} : 𝕜) * a ≤ ∑ i ∈ s, f i :=
  calc (#{i ∈ s | a ≤ f i} : 𝕜) * a
      = ∑ _i ∈ {i ∈ s | a ≤ f i}, a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ {i ∈ s | a ≤ f i}, f i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ s, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => hf i hi)

/-- **Markov's inequality, division form.** For `f` nonnegative on `s` and `a > 0`,
`#{i ∈ s | a ≤ f i} ≤ (∑ i ∈ s, f i) / a`. In probabilistic terms (uniform law on `s`):
`Pr[f ≥ a] ≤ E[f] / a`. -/
theorem card_filter_le_le_sum_div (f : ι → 𝕜) {a : 𝕜} (ha : 0 < a)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (#{i ∈ s | a ≤ f i} : 𝕜) ≤ (∑ i ∈ s, f i) / a := by
  rw [le_div_iff₀ ha]
  exact card_filter_le_mul_le_sum f a hf

/-- **Chebyshev's inequality, counting form.** For any center `μ` and `a > 0`, the deviation
level set satisfies `#{i ∈ s | a ≤ |f i - μ|} ≤ (∑ i ∈ s, (f i - μ) ^ 2) / a ^ 2`. With
`μ` the mean of `f` on `s` and the uniform law this is `Pr[|f - E[f]| ≥ a] ≤ Var[f] / a²`. -/
theorem card_filter_le_abs_sub_le_sum_sq_div (f : ι → 𝕜) (μ : 𝕜) {a : 𝕜} (ha : 0 < a) :
    (#{i ∈ s | a ≤ |f i - μ|} : 𝕜) ≤ (∑ i ∈ s, (f i - μ) ^ 2) / a ^ 2 := by
  have hsub : {i ∈ s | a ≤ |f i - μ|} ⊆ {i ∈ s | a ^ 2 ≤ (f i - μ) ^ 2} := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have h2 := pow_le_pow_left₀ ha.le hi.2 2
    rwa [sq_abs] at h2
  calc (#{i ∈ s | a ≤ |f i - μ|} : 𝕜)
      ≤ (#{i ∈ s | a ^ 2 ≤ (f i - μ) ^ 2} : 𝕜) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (∑ i ∈ s, (f i - μ) ^ 2) / a ^ 2 :=
        card_filter_le_le_sum_div _ (pow_pos ha 2) (fun i _ => sq_nonneg _)

/-- **Variance as a raw-moment identity.** The sum of squared deviations from the mean equals
`∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2 / #s`, so the numerator of Chebyshev's bound can be
computed from the raw first and second moments. -/
theorem sum_sub_mean_sq (hs : s.Nonempty) (f : ι → 𝕜) :
    ∑ i ∈ s, (f i - (∑ j ∈ s, f j) / #s) ^ 2
      = ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2 / #s := by
  have hN : (#s : 𝕜) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
  have hexp : ∀ i, (f i - (∑ j ∈ s, f j) / #s) ^ 2
      = f i ^ 2 - f i * (2 * ((∑ j ∈ s, f j) / #s))
        + ((∑ j ∈ s, f j) / #s) ^ 2 := by
    intro i; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

end Finset
