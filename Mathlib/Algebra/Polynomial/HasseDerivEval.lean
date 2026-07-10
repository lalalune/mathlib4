/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Evaluation of Hasse derivatives

`Polynomial.hasseDeriv_eval_eq_sum_range` expresses the evaluation of the `k`-th Hasse
derivative of `p` at a point `a` as the binomial-weighted, `k`-shifted coefficient sum
`∑ i ≤ natDegree p, (i.choose k) * p.coeff i * a ^ (i - k)`. It is the order-`k`
Hasse-derivative analogue of `Polynomial.eval_eq_sum_range`.
-/

public section

namespace Polynomial

open Finset

/-- The evaluation of the order-`k` Hasse derivative of `p` at `a` equals the
binomial-weighted, `k`-shifted coefficient sum
`∑ i ≤ natDegree p, (i.choose k) * p.coeff i * a ^ (i - k)`. -/
theorem hasseDeriv_eval_eq_sum_range {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) (a : R) :
    (hasseDeriv k p).eval a
      = ∑ i ∈ Finset.range (p.natDegree + 1), (i.choose k : R) * p.coeff i * a ^ (i - k) := by
  set D := p.natDegree with hD
  have hbd : (hasseDeriv k p).natDegree < D + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le p k).trans (Nat.sub_le _ _))
  rw [eval_eq_sum_range' hbd]
  have hL : ∀ n ∈ Finset.range (D + 1),
      (hasseDeriv k p).coeff n * a ^ n
        = ((n + k).choose k : R) * p.coeff (n + k) * a ^ n := by
    intro n _; rw [hasseDeriv_coeff]
  rw [Finset.sum_congr rfl hL]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1)) (fun i => k ≤ i)]
  have hlow : ∑ i ∈ (Finset.range (D + 1)).filter (fun i => ¬ k ≤ i),
        (i.choose k : R) * p.coeff i * a ^ (i - k) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [Nat.choose_eq_zero_of_lt (not_le.mp hi.2)]; simp
  rw [hlow, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1)) (fun n => n + k ≤ D)]
  have hhi : ∑ n ∈ (Finset.range (D + 1)).filter (fun n => ¬ n + k ≤ D),
        ((n + k).choose k : R) * p.coeff (n + k) * a ^ n = 0 := by
    refine Finset.sum_eq_zero (fun n hn => ?_)
    rw [Finset.mem_filter] at hn
    rw [show p.coeff (n + k) = 0 from
      coeff_eq_zero_of_natDegree_lt (by rw [← hD]; omega)]
    ring
  rw [hhi, add_zero]
  refine Finset.sum_bij' (fun i _ => i - k) (fun n _ => n + k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · intro n hn
    omega
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hik : k ≤ i := hi.2
    rw [Nat.sub_add_cancel hik]

end Polynomial
