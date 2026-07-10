/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Energy via convolution, and popular products

This file connects `Finset.convolution` with `Finset.mulEnergy`:

* `Finset.sum_convolution`: `∑ x ∈ A * B, A.convolution B x = #A * #B` — every ordered pair
  has one product.
* `Finset.mulEnergy_eq_sum_convolution_sq`: `Eₘ[A, B] = ∑ x ∈ A * B, A.convolution B x ^ 2` —
  energy is the second moment of the convolution.

It then records the two elementary "popular product" reductions that open the proof of the
Balog–Szemerédi–Gowers theorem:

* `Finset.mulEnergy_le_two_mul_sum_sq_filter`: **threshold pigeonhole** — if
  `2 * #A ^ 2 * θ ≤ Eₘ[A]`, the products of multiplicity at least `θ` carry at least half of
  the energy.
* `Finset.exists_card_le_mul_convolution`: if `#A ^ 3 ≤ K * Eₘ[A]`, some product has
  multiplicity at least `#A / (2 * K)`. Its representations form the dense bipartite graph
  that the Balog–Szemerédi–Gowers argument refines.

All statements come with additive versions via `to_additive`.
-/

public section

open scoped Combinatorics.Additive Pointwise

namespace Finset

variable {G : Type*} [Group G] [DecidableEq G]

/-- The total multiplicity over the product set is `#A * #B`: every ordered pair has one
product. -/
@[to_additive sum_addConvolution /-- The total multiplicity over the sumset is `#A * #B`:
every ordered pair has one sum. -/]
lemma sum_convolution (A B : Finset G) : ∑ x ∈ A * B, A.convolution B x = #A * #B := by
  classical
  simp only [convolution]
  rw [← card_product A B]
  refine (Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 * p.2)
    (s := A ×ˢ B) (t := A * B) ?_).symm
  rintro ⟨a, b⟩ hp
  have hp' := Finset.mem_product.1 hp
  exact mul_mem_mul hp'.1 hp'.2

/-- **Energy as the second moment of the convolution:**
`Eₘ[A, B] = ∑ x ∈ A * B, A.convolution B x ^ 2`. -/
@[to_additive addEnergy_eq_sum_addConvolution_sq /-- **Energy as the second moment of the
convolution:** `E[A, B] = ∑ x ∈ A + B, A.addConvolution B x ^ 2`. -/]
lemma mulEnergy_eq_sum_convolution_sq (A B : Finset G) :
    Eₘ[A, B] = ∑ x ∈ A * B, A.convolution B x ^ 2 := by
  rw [mulEnergy_eq_sum_sq']
  rfl

/-- **Popular-product averaging (threshold pigeonhole).** Split the product set at threshold
`θ`: if `2 * #A ^ 2 * θ ≤ Eₘ[A]`, then the products of multiplicity at least `θ` carry at
least half the energy. On the unpopular part `conv x < θ`, so its energy contribution is at
most `θ * ∑ conv = θ * #A ^ 2 ≤ Eₘ[A] / 2`. -/
@[to_additive addEnergy_le_two_mul_sum_sq_filter /-- **Popular-sum averaging (threshold
pigeonhole).** Split the sumset at threshold `θ`: if `2 * #A ^ 2 * θ ≤ E[A]`, then the sums
of multiplicity at least `θ` carry at least half the energy. -/]
lemma mulEnergy_le_two_mul_sum_sq_filter (A : Finset G) (θ : ℕ)
    (hθ : 2 * #A ^ 2 * θ ≤ Eₘ[A]) :
    Eₘ[A] ≤ 2 * ∑ x ∈ {x ∈ A * A | θ ≤ A.convolution A x}, A.convolution A x ^ 2 := by
  classical
  set P : Finset G := {x ∈ A * A | θ ≤ A.convolution A x} with hP
  set Q : Finset G := {x ∈ A * A | ¬ θ ≤ A.convolution A x} with hQ
  have hsplit : ∑ x ∈ A * A, A.convolution A x ^ 2
      = (∑ x ∈ P, A.convolution A x ^ 2) + ∑ x ∈ Q, A.convolution A x ^ 2 := by
    rw [hP, hQ,
      ← Finset.sum_filter_add_sum_filter_not (A * A) (fun x => θ ≤ A.convolution A x)]
  -- Bound the unpopular energy by `θ * #A ^ 2`.
  have hQ_bound : (∑ x ∈ Q, A.convolution A x ^ 2) ≤ θ * #A ^ 2 := by
    have hsub : Q ⊆ A * A := by rw [hQ]; exact Finset.filter_subset _ _
    calc ∑ x ∈ Q, A.convolution A x ^ 2
        ≤ ∑ x ∈ Q, θ * A.convolution A x := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          rw [hQ, mem_filter, not_le] at hx
          rw [sq]
          exact Nat.mul_le_mul_right _ (le_of_lt hx.2)
      _ = θ * ∑ x ∈ Q, A.convolution A x := by rw [Finset.mul_sum]
      _ ≤ θ * ∑ x ∈ A * A, A.convolution A x :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)
      _ = θ * #A ^ 2 := by rw [sum_convolution, sq]
  have hE : Eₘ[A] = (∑ x ∈ P, A.convolution A x ^ 2) + ∑ x ∈ Q, A.convolution A x ^ 2 := by
    rw [mulEnergy_eq_sum_convolution_sq, hsplit]
  have : Eₘ[A] ≤ (∑ x ∈ P, A.convolution A x ^ 2) + θ * #A ^ 2 := by
    rw [hE]; exact Nat.add_le_add_left hQ_bound _
  have hhalf : 2 * (θ * #A ^ 2) ≤ Eₘ[A] := by
    have : 2 * #A ^ 2 * θ = 2 * (θ * #A ^ 2) := by ring
    omega
  omega

/-- **A popular product of large multiplicity exists.** If `#A ^ 3 ≤ K * Eₘ[A]` and `A` is
nonempty, then some product `x ∈ A * A` has `#A ≤ 2 * K * A.convolution A x`. Its
representations form the dense bipartite graph that the Balog–Szemerédi–Gowers argument
refines. -/
@[to_additive exists_card_le_mul_addConvolution /-- **A popular sum of large multiplicity
exists.** If `#A ^ 3 ≤ K * E[A]` and `A` is nonempty, then some sum `x ∈ A + A` has
`#A ≤ 2 * K * A.addConvolution A x`. -/]
lemma exists_card_le_mul_convolution (A : Finset G) (K : ℕ) (hA : A.Nonempty)
    (hE : #A ^ 3 ≤ K * Eₘ[A]) :
    ∃ x ∈ A * A, #A ≤ 2 * K * A.convolution A x := by
  classical
  -- Argue by contradiction: if every multiplicity were `< #A / (2 * K)`, the energy would be
  -- too small: `2K * Eₘ[A] = 2K * ∑ conv ^ 2 ≤ ∑ conv * (2K * conv) < ∑ conv * #A = #A ^ 3`.
  by_contra hcon
  push Not at hcon
  have hbound : 2 * K * Eₘ[A] < #A ^ 3 := by
    have hstep : 2 * K * ∑ x ∈ A * A, A.convolution A x ^ 2
        ≤ ∑ x ∈ A * A, A.convolution A x * (2 * K * A.convolution A x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [sq]; exact le_of_eq (by ring)
    have hstrict : ∑ x ∈ A * A, A.convolution A x * (2 * K * A.convolution A x)
        < #A ^ 3 := by
      have hAA : (A * A).Nonempty := hA.mul hA
      have hkey : ∀ x ∈ A * A,
          A.convolution A x * (2 * K * A.convolution A x)
            ≤ A.convolution A x * (#A - 1) := by
        intro x hx
        rcases Nat.eq_zero_or_pos (A.convolution A x) with h0 | hpos
        · simp [h0]
        · exact Nat.mul_le_mul_left _ (by have := hcon x hx; omega)
      calc ∑ x ∈ A * A, A.convolution A x * (2 * K * A.convolution A x)
          ≤ ∑ x ∈ A * A, A.convolution A x * (#A - 1) :=
            Finset.sum_le_sum hkey
        _ = (∑ x ∈ A * A, A.convolution A x) * (#A - 1) := by rw [← Finset.sum_mul]
        _ = #A ^ 2 * (#A - 1) := by rw [sum_convolution, sq]
        _ < #A ^ 3 := by
            have hcard : 0 < #A := hA.card_pos
            have hsq : 0 < #A ^ 2 := pow_pos hcard 2
            have hlt : #A ^ 2 * (#A - 1) < #A ^ 2 * #A :=
              (Nat.mul_lt_mul_left hsq).mpr (by omega)
            calc #A ^ 2 * (#A - 1) < #A ^ 2 * #A := hlt
              _ = #A ^ 3 := by ring
    calc 2 * K * Eₘ[A] = 2 * K * ∑ x ∈ A * A, A.convolution A x ^ 2 := by
          rw [mulEnergy_eq_sum_convolution_sq]
      _ ≤ ∑ x ∈ A * A, A.convolution A x * (2 * K * A.convolution A x) := hstep
      _ < #A ^ 3 := hstrict
  have hmono : K * Eₘ[A] ≤ 2 * K * Eₘ[A] := by
    have h2 : 2 * K * Eₘ[A] = 2 * (K * Eₘ[A]) := by ring
    rw [h2]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hge : #A ^ 3 ≤ 2 * K * Eₘ[A] := le_trans hE hmono
  omega

end Finset
