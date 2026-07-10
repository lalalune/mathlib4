/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Counting distinct irreducible factors of a polynomial by its degree

The number of distinct normalized irreducible factors of a polynomial is at most its degree:

* `Polynomial.card_normalizedFactors_toFinset_le_natDegree`: over a field, the number of
  distinct normalized factors of `p` is at most `p.natDegree`. No separability hypothesis is
  needed: every irreducible factor of a polynomial over a field is non-constant.
* `Polynomial.card_posNatDegree_normalizedFactors_toFinset_le_natDegree`: over an integral
  domain whose polynomial ring is a UFD, the same bound for the factors of positive degree.
  Over a non-field base, degree-zero content factors may occur, so only the positive-degree
  factors are counted.
-/

public section

open Finset Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]
  [UniqueFactorizationMonoid R[X]] [NormalizationMonoid R[X]] [DecidableEq R[X]]

/-- Over an integral domain, the number of distinct positive-degree normalized factors of a
polynomial `p : R[X]` is at most `p.natDegree`. Degree-zero content factors may occur over a
non-field base, so only the factors of positive `X`-degree are counted. -/
theorem card_posNatDegree_normalizedFactors_toFinset_le_natDegree
    (p : R[X]) (hp : p ≠ 0) :
    #{q ∈ (normalizedFactors p).toFinset | 0 < q.natDegree} ≤ p.natDegree := by
  classical
  let s : Multiset R[X] := normalizedFactors p
  let sPos : Multiset R[X] := s.filter (fun q : R[X] => 0 < q.natDegree)
  have hzero : (0 : R[X]) ∉ s := by
    simpa [s] using (zero_notMem_normalizedFactors p)
  have hfin :
      #{q ∈ (normalizedFactors p).toFinset | 0 < q.natDegree} = sPos.toFinset.card := by
    congr
    simp [s, sPos, Multiset.toFinset_filter]
  have hcard_toFinset : sPos.toFinset.card ≤ sPos.card :=
    Multiset.toFinset_card_le sPos
  have hcard_le_sum : sPos.card ≤ (sPos.map natDegree).sum := by
    have hmem : ∀ x ∈ sPos.map natDegree, 1 ≤ x := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact (Multiset.mem_filter.1 hq).2
    have h := Multiset.card_nsmul_le_sum hmem
    simpa [Multiset.card_map, smul_eq_mul, mul_one] using h
  have hsplit :
      (s.map natDegree).sum
        = (sPos.map natDegree).sum
          + (((s.filter (fun q : R[X] => ¬ 0 < q.natDegree))).map natDegree).sum := by
    conv_lhs => rw [← Multiset.filter_add_not (fun q : R[X] => 0 < q.natDegree) s]
    rw [Multiset.map_add, Multiset.sum_add]
  have hpos_sum_le : (sPos.map natDegree).sum ≤ (s.map natDegree).sum := by
    rw [hsplit]
    exact Nat.le_add_right _ _
  have hsum : (s.map natDegree).sum = p.natDegree := by
    have hprod : s.prod.natDegree = (s.map natDegree).sum :=
      natDegree_multiset_prod (t := s) hzero
    have hassoc : Associated s.prod p := by
      simpa [s] using (prod_normalizedFactors (a := p) hp)
    have hdeg : s.prod.natDegree = p.natDegree :=
      natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)
    rw [← hprod, hdeg]
  rw [hfin]
  exact hcard_toFinset.trans (hcard_le_sum.trans (hpos_sum_le.trans hsum.le))

variable {K : Type*} [Field K] [DecidableEq K]

/-- Over a field, the number of distinct normalized irreducible factors of a polynomial
`p : K[X]` is at most `p.natDegree`. No separability hypothesis is needed: each irreducible
factor has positive degree because nonunits over a field are non-constant. -/
theorem card_normalizedFactors_toFinset_le_natDegree (p : K[X]) :
    (normalizedFactors p).toFinset.card ≤ p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (Multiset.toFinset_card_le _).trans ?_
  have hzero : (0 : K[X]) ∉ normalizedFactors p := zero_notMem_normalizedFactors p
  have hsum : ((normalizedFactors p).map natDegree).sum = p.natDegree := by
    have h1 : (normalizedFactors p).prod.natDegree = ((normalizedFactors p).map natDegree).sum :=
      natDegree_multiset_prod (normalizedFactors p) hzero
    have h2 : (normalizedFactors p).prod.natDegree = p.natDegree :=
      natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hp))
    rw [← h1, h2]
  have hmem : ∀ x ∈ (normalizedFactors p).map natDegree, 1 ≤ x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    exact (irreducible_of_normalized_factor q hq).natDegree_pos
  have key := Multiset.card_nsmul_le_sum hmem
  simp only [Multiset.card_map, smul_eq_mul, mul_one, hsum] at key
  exact key

end Polynomial
