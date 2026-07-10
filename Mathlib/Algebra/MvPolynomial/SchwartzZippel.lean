/-
Copyright (c) 2023 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Yaël Dillies, Andrew Yang
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Order.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# The Schwartz-Zippel lemma

This file contains a proof of the
[Schwartz-Zippel](https://en.wikipedia.org/wiki/Schwartz%E2%80%93Zippel_lemma) lemma.

This lemma tells us that the probability that a nonzero multivariable polynomial over an integral
domain evaluates to zero at a random point is bounded by the degree of the polynomial over the size
of the field, or more generally, that a nonzero multivariable polynomial over any integral domain
has a low probability of being zero when evaluated at points drawn at random from some finite subset
of the field. This lemma is useful as a probabilistic polynomial identity test.

## Main results

- `MvPolynomial.schwartz_zippel_sup_sum`:
  Sharper version of Schwartz-Zippel for a dependent product of sets `S i`, with the RHS being
  the supremum of `∑ i, degᵢ s / #(S i)` ranging over monomials `s` of the polynomial.
- `MvPolynomial.schwartz_zippel_sum_degreeOf`:
  Schwartz-Zippel for a dependent product of sets `S i`,
  with the RHS being the sum of `degᵢ p / #(S i)`.
- `MvPolynomial.schwartz_zippel_totalDegree`:
  Nondependent version of `schwartz_zippel_sup_sum`, with the RHS being `p.totalDegree / #S`.

## TODO

* Generalize to polynomials over arbitrary variable types
* Prove the stronger statement that one can replace the degrees of `p` in the RHS by the degrees of
  the maximal monomial of `p` in some lexicographic order.
* Write a tactic to apply this lemma to a given polynomial

## References

* [demillo_lipton_1978]
* [schwartz_1980]
* [zippel_1979]
-/

public section

open Fin Finset Fintype

local notation:70 s:70 " ^^ " n:71 => piFinset fun i : Fin n ↦ s i

namespace MvPolynomial
variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

-- A user should be able to provide `hp` as a named argument
-- regardless of whether one has used pattern-matching or induction to prove the lemma.
set_option linter.unusedVariables false in
/-- The **Schwartz-Zippel lemma**

For a nonzero multivariable polynomial `p` over an integral domain, the probability that `p`
evaluates to zero at points drawn at random from a product of finite subsets `S i` of the integral
domain is bounded by the supremum of `∑ i, degᵢ s / #(S i)` ranging over monomials `s` of `p`. -/
lemma schwartz_zippel_sup_sum :
    ∀ {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Fin n → Finset R),
      #{x ∈ S ^^ n | eval x p = 0} / ∏ i, (#(S i) : ℚ≥0) ≤
        p.support.sup fun s ↦ ∑ i, (s i / #(S i) : ℚ≥0)
  | 0, p, hp, S => by
    -- Because `p` is a polynomial over zero variables, it is constant.
    rw [p.eq_C_of_isEmpty] at *
    simp [C_ne_zero.mp hp]
    -- Now, assume that the theorem holds for all polynomials in `n` variables.
  | n + 1, p, hp, S => by
    -- We can consider `p` to be a polynomial over multivariable polynomials in one fewer variables.
    set p' : Polynomial (MvPolynomial (Fin n) R) := finSuccEquiv R n p with hp'
    -- Since `p` is not identically zero, there is some `k` such that `pₖ` is not identically zero.
    -- WLOG `k` is the largest such.
    set k := p'.natDegree with hk
    set pₖ := p'.leadingCoeff with hpₖ
    have hp'₀ : p' ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 hp
    have hpₖ₀ : pₖ ≠ 0 := by simpa [pₖ, k]
    calc
      -- We split the set of possible zeros into a union of two cases.
      #{x ∈ S ^^ (n + 1) | eval x p = 0} / ∏ i, (#(S i) : ℚ≥0)
          -- In the first case, `pₖ` evaluates to `0`.
        = #{x ∈ S ^^ (n + 1) | eval x p = 0 ∧ eval (tail x) pₖ = 0} / ∏ i, (#(S i) : ℚ≥0)
          -- In the second case, `pₖ` does not evaluate to `0`.
          + #{x ∈ S ^^ (n + 1) | eval x p = 0 ∧ eval (tail x) pₖ ≠ 0} / ∏ i, (#(S i) : ℚ≥0) := by
        rw [← add_div, ← Nat.cast_add, ← card_union_add_card_inter, filter_union_right,
          ← filter_and]
        simp [← and_or_left, em, and_and_and_comm]
      _ ≤ (pₖ.support.sup fun s ↦ ∑ i, (s i / #(S i.succ) : ℚ≥0)) + p.degreeOf 0 / #(S 0) := ?_
      _ ≤ p.support.sup fun s ↦ ∑ i, (s i / #(S i) : ℚ≥0) := ?_
    · gcongr ?_ + ?_
      · -- We bound the size of the first set by induction
        calc
          #{x ∈ S ^^ (n + 1) | eval x p = 0 ∧ eval (tail x) pₖ = 0} / ∏ i, (#(S i) : ℚ≥0)
            ≤ #{x ∈ S ^^ (n + 1) | eval (tail x) pₖ = 0} / ∏ i, (#(S i) : ℚ≥0) := by
            gcongr with x; exact And.right
          _ = #(S 0) * #{xₜ ∈ tail S ^^ n | eval xₜ pₖ = 0}
              / (#(S 0) * (∏ i, #(S (.succ i)) : ℚ≥0)) := by
            rw [card_consEquiv_filter_piFinset S fun x ↦ eval x pₖ = 0, prod_univ_succ, tail_def]
            norm_cast
          _ ≤ #{xₜ ∈ tail S ^^ n | eval xₜ pₖ = 0} / ∏ i, (#(S (.succ i)) : ℚ≥0) :=
            mul_div_mul_left_le (by positivity)
          _ ≤ (pₖ.support.sup fun s ↦ ∑ i, (s i / #(S (.succ i)) : ℚ≥0)) :=
            schwartz_zippel_sup_sum hpₖ₀ _
      · -- We bound the second set by noting that if `x` is in it, then `x₀` is the root of
        -- the univariate polynomial`pₓ` obtained by evaluating each (multivariate polynomial)
        -- coefficient at `xₜ`. Since `pₓ` has degree `k`, there are at most `k` such `x₀` for
        -- each `xₜ`, which gives the result.
        calc
          #{x ∈ S ^^ (n + 1) | eval x p = 0 ∧ eval (tail x) pₖ ≠ 0} / ∏ i, (#(S i) : ℚ≥0)
            ≤ ↑(p.degreeOf 0 * ∏ i, #(S (.succ i))) / ∏ i, (#(S i) : ℚ≥0) := ?_
          _ = p.degreeOf 0 * (∏ i, #(S (.succ i))) / (#(S 0) * ∏ i, #(S (.succ i))) := by
            norm_cast; rw [prod_univ_succ]
          _ ≤ (p.degreeOf 0 / #(S 0) : ℚ≥0) := mul_div_mul_right_le (by positivity)
        gcongr
        calc
          #{x ∈ S ^^ (n + 1) | eval x p = 0 ∧ eval (tail x) pₖ ≠ 0}
            = #{x ∈ S ^^ (n + 1) | eval (tail x) pₖ ≠ 0 ∧ eval x p = 0} := by simp_rw [and_comm]
          _ = #({xₜ ∈ tail S ^^ n | eval xₜ pₖ ≠ 0}.biUnion fun xₜ ↦ image (fun x₀ ↦ (x₀, xₜ))
                {x₀ ∈ S 0 | eval (cons x₀ xₜ) p = 0}) := by
            rw [← filter_filter, filter_piFinset_eq_map_consEquiv S (fun r ↦ eval r pₖ ≠ 0),
              filter_map, card_map, product_eq_biUnion_right, filter_biUnion]
            simp [filter_image]
            rfl
          _ ≤ ∑ xₜ ∈ tail S ^^ n with eval xₜ pₖ ≠ 0,
                #(image (fun x₀ ↦ (x₀, xₜ)) {x₀ ∈ S 0 | eval (cons x₀ xₜ) p = 0}) :=
            card_biUnion_le
          _ ≤ ∑ xₜ ∈ tail S ^^ n with eval xₜ pₖ ≠ 0, #{x₀ ∈ S 0 | eval (cons x₀ xₜ) p = 0} := by
            gcongr; exact card_image_le
          _ ≤ ∑ xₜ ∈ tail S ^^ n with eval xₜ pₖ ≠ 0, p.degreeOf 0 := ?_
          _ ≤ ∑ _xₜ ∈ tail S ^^ n, p.degreeOf 0 := by gcongr; exact filter_subset ..
          _ = p.degreeOf 0 * ∏ i, #(S (.succ i)) := by simp [mul_comm, tail]
        gcongr with xₜ hxₜ
        set pₓ := p'.map (eval xₜ) with hpₓ
        have hpₓdeg : pₓ.natDegree = k := by
          rw [hpₓ, hk, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (mem_filter.1 hxₜ).2]
        have hpₓ₀ : pₓ ≠ 0 := fun h ↦ (mem_filter.1 hxₜ).2 <| by
          rw [hpₖ, Polynomial.leadingCoeff, ← hk, ← hpₓdeg, h, Polynomial.natDegree_zero,
            ← Polynomial.coeff_map, ← hpₓ, h, Polynomial.coeff_zero]
        calc
          #{x₀ ∈ S 0 | eval (cons x₀ xₜ) p = 0} ≤ #pₓ.roots.toFinset := by
            gcongr
            simp +contextual [subset_iff, eval_eq_eval_mv_eval', pₓ, hpₓ₀, p']
          _ ≤ Multiset.card pₓ.roots := pₓ.roots.toFinset_card_le
          _ ≤ pₓ.natDegree := pₓ.card_roots'
          _ = k := hpₓdeg
          _ ≤ p.degreeOf 0 := by
            have :
              (ofLex (AddMonoidAlgebra.supDegree toLex p'.leadingCoeff)).cons k ∈ p.support := by
              rwa [← mem_support_coeff_finSuccEquiv, mem_support_iff, ← hp', hk,
                ← Polynomial.leadingCoeff, ← hpₖ, ← leadingCoeff_toLex,
                AddMonoidAlgebra.leadingCoeff_ne_zero toLex.injective]
            simpa using monomial_le_degreeOf 0 this
    · rw [Finset.sup_add (support_nonempty.mpr hpₖ₀)]
      apply Finset.sup_le
      rintro i hi
      refine le_sup_of_le (mem_support_coeff_finSuccEquiv.mp hi) ?_
      rw [Fin.sum_univ_succ, add_comm]
      dsimp
      gcongr
      simp [natDegree_finSuccEquiv, p']

/-- The **Schwartz-Zippel lemma**

For a nonzero multivariable polynomial `p` over an integral domain, the probability that `p`
evaluates to zero at points drawn at random from a product of finite subsets `S i` of the integral
domain is bounded by the sum of `degᵢ p / #(S i)`. -/
lemma schwartz_zippel_sum_degreeOf {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Fin n → Finset R) :
    #{x ∈ S ^^ n | eval x p = 0} / ∏ i, (#(S i) : ℚ≥0) ≤ ∑ i, (p.degreeOf i / #(S i) : ℚ≥0) := by
  calc
    _ ≤ p.support.sup fun s ↦ ∑ i, (s i / #(S i) : ℚ≥0) := schwartz_zippel_sup_sum hp S
    _ ≤ ∑ i, (p.degreeOf i / #(S i) : ℚ≥0) := Finset.sup_le fun s hs ↦ by
      gcongr with i; exact monomial_le_degreeOf i hs

/-- The **Schwartz-Zippel lemma**

For a nonzero multivariable polynomial `p` over an integral domain, the probability that `p`
evaluates to zero at points drawn at random from some finite subset `S` of the integral domain is
bounded by the degree of `p` over `#S`. This version presents this lemma in terms of `Finset`. -/
lemma schwartz_zippel_totalDegree {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
    #{f ∈ piFinset fun _ ↦ S | eval f p = 0} / (#S ^ n : ℚ≥0) ≤ p.totalDegree / #S :=
  calc
    _ = #{f ∈ piFinset fun _ ↦ S | eval f p = 0} / (∏ i : Fin n, #S : ℚ≥0) := by simp
    _ ≤ p.support.sup fun s ↦ ∑ i, (s i / #S : ℚ≥0) := schwartz_zippel_sup_sum hp _
    _ = p.totalDegree / #S := by
      obtain rfl | hs := S.eq_empty_or_nonempty
      · simp
      simp_rw [totalDegree, Nat.cast_finsetSup]
      rw [sup_div₀ (by positivity)]
      simp [← sum_div, Finsupp.sum_fintype]


/-!
### Existence forms

When the total degree is strictly below the sample-set size, the counting bound forces the
zero set to be a proper subset of the cube, so a non-vanishing point exists; multiplying by
the Vandermonde difference product upgrades this to a non-vanishing point with pairwise
distinct coordinates.
-/

section ExistenceForms

omit [DecidableEq R]

/-- **Schwartz-Zippel, existence form (Finset version).** Over an integral domain `R`, a
nonzero polynomial `p` whose total degree is strictly below the size of a sample set `S` has
a point `f : Fin n → R` with all coordinates in `S` at which `eval f p ≠ 0`. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card_finset {n : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R)
    (hdeg : p.totalDegree < #S) :
    ∃ f : Fin n → R, (∀ i, f i ∈ S) ∧ eval f p ≠ 0 := by
  classical
  set Z : Finset (Fin n → R) := {f ∈ piFinset fun _ ↦ S | eval f p = 0} with hZ
  have hScard_pos : 0 < #S := lt_of_le_of_lt (Nat.zero_le _) hdeg
  have hSne : S.Nonempty := Finset.card_pos.mp hScard_pos
  have hsz : (#Z : ℚ≥0) / ((#S : ℚ≥0) ^ n) ≤ p.totalDegree / #S :=
    schwartz_zippel_totalDegree hp S
  -- From `#Z / #S ^ n ≤ deg / #S` and `deg < #S` we get `#Z * #S < #S * #S ^ n`.
  have hScast : (0 : ℚ≥0) < (#S : ℚ≥0) := by exact_mod_cast hScard_pos
  have hbound : (#Z : ℚ≥0) * #S < (#S : ℚ≥0) * ((#S : ℚ≥0) ^ n) := by
    have hdeg' : (p.totalDegree : ℚ≥0) < (#S : ℚ≥0) := by exact_mod_cast hdeg
    calc (#Z : ℚ≥0) * #S
        = ((#Z : ℚ≥0) / ((#S : ℚ≥0) ^ n)) * (((#S : ℚ≥0) ^ n) * #S) := by
          field_simp
      _ ≤ ((p.totalDegree : ℚ≥0) / #S) * (((#S : ℚ≥0) ^ n) * #S) := by
          gcongr
      _ = (p.totalDegree : ℚ≥0) * ((#S : ℚ≥0) ^ n) := by
          field_simp
      _ < (#S : ℚ≥0) * ((#S : ℚ≥0) ^ n) := by gcongr
  -- Cancel `#S > 0` to get `#Z < #S ^ n`, the cardinality of the cube.
  have hZlt : #Z < #(piFinset fun _ : Fin n ↦ S) := by
    rw [card_piFinset_const]
    have hkey : (#Z : ℚ≥0) < ((#S : ℚ≥0) ^ n) := by
      have h := hbound
      rw [mul_comm (#S : ℚ≥0) ((#S : ℚ≥0) ^ n)] at h
      exact lt_of_mul_lt_mul_right h (le_of_lt hScast)
    exact_mod_cast hkey
  obtain ⟨f, hf⟩ := Finset.sdiff_nonempty_of_card_lt_card hZlt
  rw [Finset.mem_sdiff] at hf
  refine ⟨f, fun i => mem_piFinset.mp hf.1 i, fun hcontra => ?_⟩
  exact hf.2 (Finset.mem_filter.mpr ⟨hf.1, hcontra⟩)

/-- **Schwartz-Zippel, existence form over a finite field.** A nonzero polynomial `p` whose
total degree is strictly below `Fintype.card F` has a point `r` with `eval r p ≠ 0`. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {p : MvPolynomial (Fin n) F} (hp : p ≠ 0)
    (hdeg : p.totalDegree < Fintype.card F) :
    ∃ r : Fin n → F, eval r p ≠ 0 := by
  classical
  obtain ⟨f, _, hf⟩ := exists_eval_ne_zero_of_totalDegree_lt_card_finset hp
    (S := (Finset.univ : Finset F)) (by simpa [Finset.card_univ] using hdeg)
  exact ⟨f, hf⟩

/-! ### Distinct-coordinate upgrade -/

/-- The Vandermonde difference polynomial `∏ i < j, (X i - X j)` in `n` variables. -/
noncomputable def vandermondeDiff (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R :=
  ∏ q ∈ {q : Fin n × Fin n | q.1 < q.2}, (X q.1 - X q.2)

/-- A point evaluates the Vandermonde difference to a nonzero value iff its coordinates are
pairwise distinct (over a domain). -/
theorem eval_vandermondeDiff_ne_zero_iff {n : ℕ} (f : Fin n → R) :
    eval f (vandermondeDiff R n) ≠ 0 ↔ Function.Injective f := by
  classical
  rw [vandermondeDiff, map_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h (i, j) (by simpa using hlt)
      simp [hij] at this
    · have := h (j, i) (by simpa using hgt)
      simp [hij] at this
  · intro hinj q hq
    rw [Finset.mem_filter] at hq
    simp only [map_sub, eval_X, sub_ne_zero]
    exact fun hcontra => (ne_of_lt hq.2) (hinj hcontra)

/-- The total degree of the Vandermonde difference is at most `n * (n - 1) / 2`. -/
theorem totalDegree_vandermondeDiff_le {n : ℕ} :
    (vandermondeDiff R n).totalDegree ≤ n * (n - 1) / 2 := by
  classical
  rw [vandermondeDiff]
  refine le_trans (totalDegree_finsetProd _ _) ?_
  have hbound : ∀ q ∈ ({q : Fin n × Fin n | q.1 < q.2} : Finset _),
      (X (R := R) q.1 - X q.2).totalDegree ≤ 1 := by
    intro q _
    refine le_trans (totalDegree_sub _ _) ?_
    simp [totalDegree_X]
  refine le_trans (Finset.sum_le_sum hbound) ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  -- the number of strict pairs is `n * (n - 1) / 2`.
  have hcard : #({q : Fin n × Fin n | q.1 < q.2} : Finset _) = n * (n - 1) / 2 := by
    rw [← Finset.sum_range_id n]
    -- fiber the strict pairs over the second coordinate `j`; each fiber has `j` elements.
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun q : Fin n × Fin n => (q.2 : ℕ)) (t := Finset.range n)
      (fun q _ => by simp [q.2.2])]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have hjlt : j < n := hj
    have hstep : #({q ∈ ({q : Fin n × Fin n | q.1 < q.2} : Finset _) | (q.2 : ℕ) = j}) = j := by
      rw [Finset.filter_filter]
      have hbij : #({q : Fin n × Fin n | q.1 < q.2 ∧ (q.2 : ℕ) = j} : Finset _)
          = #({i : Fin n | (i : ℕ) < j} : Finset _) := by
        apply Finset.card_bij (fun q _ => q.1)
        · rintro ⟨a, b⟩ hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rw [← hq.2]; exact_mod_cast hq.1
        · rintro ⟨a, b⟩ hq ⟨c, d⟩ hq' h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
          simp only at h
          have : b = d := by
            apply Fin.ext; rw [hq.2, hq'.2]
          subst h this; rfl
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨(i, ⟨j, hjlt⟩), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl⟩
          exact_mod_cast hi
      rw [hbij]
      -- count `i : Fin n` with `(i : ℕ) < j`: this is `Finset.Iio ⟨j, _⟩`, of card `j`.
      have heq : ({i : Fin n | (i : ℕ) < j} : Finset _)
          = Finset.Iio (⟨j, hjlt⟩ : Fin n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
          Fin.lt_def]
      rw [heq, Fin.card_Iio]
    convert hstep using 2
  rw [hcard]

/-- **Schwartz-Zippel with distinct coordinates.** If `p.totalDegree + n * (n - 1) / 2 < #S`
for a sample set `S` over an integral domain, then there is an injection `φ : Fin n ↪ R` with
all coordinates in `S` and `eval (φ ·) p ≠ 0`.

Multiplying `p` by the Vandermonde difference forces the non-vanishing point to have
pairwise-distinct coordinates. -/
theorem exists_embedding_eval_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Finset R) (hdeg : p.totalDegree + n * (n - 1) / 2 < #S) :
    ∃ φ : Fin n ↪ R, (∀ i, φ i ∈ S) ∧ eval (φ ·) p ≠ 0 := by
  classical
  set q : MvPolynomial (Fin n) R := p * vandermondeDiff R n with hq
  -- `vandermondeDiff ≠ 0`: product of nonzero factors over a domain.
  have hVne : vandermondeDiff R n ≠ 0 := by
    rw [vandermondeDiff, Finset.prod_ne_zero_iff]
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [sub_ne_zero]
    exact fun hXeq => (ne_of_lt hx.2) (MvPolynomial.X_injective hXeq)
  have hqne : q ≠ 0 := mul_ne_zero hp hVne
  -- total degree of `q` is below `#S`.
  have hqdeg : q.totalDegree < #S := by
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    exact lt_of_le_of_lt (Nat.add_le_add_left totalDegree_vandermondeDiff_le _) hdeg
  -- find a non-vanishing point of `q` inside `S`.
  obtain ⟨f, hfS, hfq⟩ := exists_eval_ne_zero_of_totalDegree_lt_card_finset hqne S hqdeg
  rw [hq, map_mul, mul_ne_zero_iff] at hfq
  -- `f` has distinct coordinates, hence is an embedding.
  exact ⟨⟨f, (eval_vandermondeDiff_ne_zero_iff f).mp hfq.2⟩, hfS, hfq.1⟩

/-- **Distinct-coordinate Schwartz-Zippel over an arbitrary finite variable type.** For a
nonzero `p : MvPolynomial σ R` with `σ` a `Fintype` and
`p.totalDegree + #σ * (#σ - 1) / 2 < #S`, there is an injection `φ : σ ↪ R` with all values
in `S` and `eval (φ ·) p ≠ 0`. -/
theorem exists_embedding_eval_ne_zero_fintype {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ R} (hp : p ≠ 0) (S : Finset R)
    (hdeg : p.totalDegree + Fintype.card σ * (Fintype.card σ - 1) / 2 < #S) :
    ∃ φ : σ ↪ R, (∀ i, φ i ∈ S) ∧ eval (φ ·) p ≠ 0 := by
  classical
  set e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ with he
  have hp'ne : renameEquiv R e p ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
  have hdeg' : (renameEquiv R e p).totalDegree = p.totalDegree := totalDegree_renameEquiv e p
  obtain ⟨ψ, hψS, hψ⟩ := exists_embedding_eval_ne_zero hp'ne S (by rw [hdeg']; exact hdeg)
  refine ⟨e.toEmbedding.trans ψ, fun i => hψS _, ?_⟩
  have hkey : eval (ψ ·) (renameEquiv R e p) = eval (fun i => ψ (e i)) p := by
    rw [renameEquiv_apply, eval_rename]
    rfl
  exact hkey ▸ hψ

end ExistenceForms

end MvPolynomial
