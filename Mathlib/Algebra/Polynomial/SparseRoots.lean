/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Root multiplicity of sparse polynomials in characteristic `p`

A nonzero polynomial over a field of characteristic `p` that is a sum of `N` distinct monomials
and has degree `< p` is not divisible by `(X - C a) ^ N` for any `a ≠ 0`. Equivalently, its root
multiplicity at any nonzero point is strictly less than the number of its monomials. This is
Lemma 6 of [Heath-Brown–Konyagin][heathbrown-konyagin2000], the non-vanishing heart of the
Stepanov method for additive equations in multiplicative subgroups.

The proof is an induction on the number of monomials via the Euler-type combination
`g = X * P' - natDegree P • P`, which kills the top monomial and (because all exponents are
distinct naturals `< p`) keeps every other one alive, while `(X - C a) ^ N ∣ P` forces
`(X - C a) ^ (N - 1) ∣ g`.

The degree hypothesis is essential in characteristic `p`: `(X - 1) ^ p = X ^ p - 1` is a sum of
two distinct monomials divisible by `(X - 1) ^ p` — Frobenius destroys the statement the moment
degrees reach `p`. The hypothesis `a ≠ 0` is also needed, as `X ^ N` shows.

## Main results

* `Polynomial.eulerComb`: the Euler combination `X * P' - natDegree P • P`.
* `Polynomial.not_pow_card_support_dvd`: for `a ≠ 0`, `P ≠ 0`, `P.natDegree < p`,
  `¬ (X - C a) ^ #P.support ∣ P`.
* `Polynomial.rootMultiplicity_lt_card_support`: under the same hypotheses,
  `P.rootMultiplicity a < #P.support`.

## References

* [D. R. Heath-Brown, S. V. Konyagin, *New bounds for Gauss sums derived from kth powers, and
  for Heilbronn's exponential sum*][heathbrown-konyagin2000]
-/

@[expose] public section

namespace Polynomial

open Finset

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

/-- The Euler-type combination `X * P' - natDegree P • P`. Its coefficient at `l` is
`(l - natDegree P) * P.coeff l`, so it kills the top monomial of `P` while, in characteristic
`p > natDegree P`, keeping every other monomial alive. -/
noncomputable def eulerComb (P : F[X]) : F[X] :=
  X * derivative P - C ((P.natDegree : F)) * P

theorem eulerComb_coeff (P : F[X]) (l : ℕ) :
    (eulerComb P).coeff l = ((l : F) - (P.natDegree : F)) * P.coeff l := by
  rcases l with _ | m
  · simp [eulerComb]
  · rw [eulerComb, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

/-- The support of the Euler combination is the original support minus the top exponent,
provided all exponents lie below the characteristic. -/
theorem support_eulerComb {P : F[X]} (hdeg : P.natDegree < p) :
    (eulerComb P).support = P.support.erase P.natDegree := by
  ext l
  rw [Finset.mem_erase, mem_support_iff, mem_support_iff, eulerComb_coeff, mul_ne_zero_iff]
  constructor
  · rintro ⟨hcast, hco⟩
    exact ⟨fun h => hcast (by rw [h, sub_self]), hco⟩
  · rintro ⟨hne, hco⟩
    have hl : l < p := lt_of_le_of_lt (le_natDegree_of_ne_zero hco) hdeg
    exact ⟨sub_ne_zero.mpr fun h =>
      hne (CharP.natCast_injOn_Iio F p (Set.mem_Iio.2 hl) (Set.mem_Iio.2 hdeg) h), hco⟩

/-- Divisibility transfers from `P` to its Euler combination, losing one power:
`(X - C a) ^ (N + 1) ∣ P` implies `(X - C a) ^ N ∣ eulerComb P`. -/
theorem pow_dvd_eulerComb_of_pow_dvd {a : F} {P : F[X]} {N : ℕ}
    (hdvd : (X - C a) ^ (N + 1) ∣ P) :
    (X - C a) ^ N ∣ eulerComb P := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hderiv : derivative P
      = (X - C a) ^ N * (((N : F) + 1) • Q + (X - C a) * derivative Q) := by
    rw [hQ, derivative_mul, derivative_pow, derivative_X_sub_C]
    push_cast
    ring_nf
    simp only [smul_eq_C_mul]
    ring
  refine ⟨X * (((N : F) + 1) • Q + (X - C a) * derivative Q)
    - C ((P.natDegree : F)) * ((X - C a) * Q), ?_⟩
  rw [eulerComb, hderiv, hQ]
  ring

private theorem not_pow_card_support_dvd_aux {a : F} (ha : a ≠ 0) :
    ∀ (N : ℕ) (P : F[X]), P ≠ 0 → P.natDegree < p → #P.support ≤ N →
      ¬ (X - C a) ^ #P.support ∣ P := by
  intro N
  induction N with
  | zero =>
    intro P hP _ hcard
    exact absurd (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
      (support_eq_empty.ne.mpr hP ∘ id)
  | succ N ih =>
    intro P hP hdeg hcard hdvd
    rcases Nat.lt_or_ge #P.support (N + 1) with hlt | hge
    · exact ih P hP hdeg (Nat.lt_succ_iff.mp hlt) hdvd
    have hcardeq : #P.support = N + 1 := le_antisymm hcard hge
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · -- single monomial: a nonzero monomial has no nonzero root
      subst hN0
      obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcardeq
      have hroot : P.eval a = 0 := by
        have h1 : (X - C a) ∣ P := by simpa [hcardeq] using hdvd
        exact dvd_iff_isRoot.mp h1
      have heval : P.eval a = P.coeff l * a ^ l := by
        rw [eval_eq_sum, sum_def, hl]
        simp
      have hco : P.coeff l ≠ 0 :=
        mem_support_iff.mp (hl ▸ Finset.mem_singleton_self l)
      rw [heval] at hroot
      exact (mul_ne_zero hco (pow_ne_zero l ha)) hroot
    · -- `N ≥ 1`: pass to the Euler combination
      set g := eulerComb P with hg
      have hsupp : g.support = P.support.erase P.natDegree := support_eulerComb hdeg
      have hmem : P.natDegree ∈ P.support := natDegree_mem_support_of_nonzero hP
      have hgcard : #g.support = N := by
        rw [hsupp, Finset.card_erase_of_mem hmem, hcardeq]
        omega
      have hg0 : g ≠ 0 := by
        intro h0
        have : #g.support = 0 := by rw [h0]; simp
        omega
      have hgdeg : g.natDegree < p := by
        have h1 : g.natDegree ∈ g.support := natDegree_mem_support_of_nonzero hg0
        have h2 : g.natDegree ∈ P.support := by
          rw [hsupp] at h1
          exact Finset.mem_of_mem_erase h1
        exact lt_of_le_of_lt (le_natDegree_of_mem_supp _ h2) hdeg
      have hdvdg : (X - C a) ^ N ∣ g := by
        rw [hg]
        refine pow_dvd_eulerComb_of_pow_dvd ?_
        rw [← hcardeq]
        exact hdvd
      have := ih g hg0 hgdeg (le_of_eq hgcard)
      rw [hgcard] at this
      exact this hdvdg

/-- **The sparse-polynomial shift-divisibility bound** ([Heath-Brown–Konyagin, Lemma
6][heathbrown-konyagin2000]). Over a field of characteristic `p`, a nonzero polynomial of degree
`< p` that is a sum of `N` distinct monomials is not divisible by `(X - C a) ^ N`, for any
`a ≠ 0`. Sharp: `(X - 1) ^ p = X ^ p - 1` (two monomials) shows the degree hypothesis cannot be
dropped, and `X ^ N` shows `a ≠ 0` is needed. -/
theorem not_pow_card_support_dvd {a : F} (ha : a ≠ 0) {P : F[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree < p) :
    ¬ (X - C a) ^ #P.support ∣ P :=
  not_pow_card_support_dvd_aux ha #P.support P hP hdeg le_rfl

/-- The root multiplicity of a sparse polynomial at a nonzero point is strictly less than the
number of its monomials, in characteristic `p` above the degree. -/
theorem rootMultiplicity_lt_card_support {a : F} (ha : a ≠ 0) {P : F[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree < p) :
    P.rootMultiplicity a < #P.support := by
  by_contra hle
  exact not_pow_card_support_dvd ha hP hdeg
    ((le_rootMultiplicity_iff hP).mp (not_lt.mp hle))

end Polynomial
