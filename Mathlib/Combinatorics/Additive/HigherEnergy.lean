/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Higher-order (`r`-fold) multiplicative and additive energy

`Finset.mulEnergy s t` counts quadruples `(a₁, a₂, b₁, b₂) ∈ s × s × t × t` with
`a₁ * b₁ = a₂ * b₂` — the `2`-fold energy. This file introduces the **`r`-fold energy**

  `mulREnergy r s = #{(v, w) ∈ sʳ × sʳ | ∏ i, v i = ∏ i, w i}`,

the number of pairs of `r`-tuples drawn from `s` with equal product, together with its additive
counterpart `addREnergy`. The `r`-fold additive energy is the basic quantity behind the `2r`-th
moment method for exponential sums and the sum-product / Bourgain–Glibichuk–Konyagin
character-sum estimates. This file records its elementary properties:

* `Finset.mulREnergy_mono`: monotonicity in the set.
* `Finset.card_pow_le_mulREnergy`: the diagonal lower bound `#s ^ r ≤ mulREnergy r s`.
* `Finset.mulREnergy_le`: the trivial upper bound `mulREnergy r s ≤ #s ^ (2 * r - 1)` in a
  group, by fibering over one tuple and observing that the last coordinate of the other is
  forced by the product equation.
-/

@[expose] public section

open Finset Fintype

namespace Finset

section CommMonoid

variable {α : Type*} [CommMonoid α] [DecidableEq α] {r : ℕ} {s t : Finset α}

/-- The **`r`-fold multiplicative energy** of a finset `s`: the number of pairs of `r`-tuples
`(v, w) ∈ sʳ × sʳ` with `∏ i, v i = ∏ i, w i`. -/
@[to_additive /-- The **`r`-fold additive energy** of a finset `s`: the number of
pairs of `r`-tuples `(v, w) ∈ sʳ × sʳ` with `∑ i, v i = ∑ i, w i`. For `r = 2` this
coincides with `Finset.addEnergy s s` up to the pairing of the four coordinates. -/]
noncomputable def mulREnergy (r : ℕ) (s : Finset α) : ℕ :=
  #{x ∈ (piFinset fun _ : Fin r => s) ×ˢ (piFinset fun _ : Fin r => s) |
      ∏ i, x.1 i = ∏ i, x.2 i}

/-- The `r`-fold multiplicative energy is monotone in the set. -/
@[to_additive (attr := gcongr)
/-- The `r`-fold additive energy is monotone in the set. -/]
lemma mulREnergy_mono (hst : s ⊆ t) : mulREnergy r s ≤ mulREnergy r t := by
  unfold mulREnergy
  apply card_le_card
  intro x hx
  have hx' := mem_filter.1 hx
  have hxp := mem_product.1 hx'.1
  refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hx'.2⟩
  · exact mem_piFinset.2 (fun i => hst (mem_piFinset.1 hxp.1 i))
  · exact mem_piFinset.2 (fun i => hst (mem_piFinset.1 hxp.2 i))

/-- **Diagonal lower bound:** the `r`-fold multiplicative energy is at least `#s ^ r`,
witnessed by the diagonal pairs `(v, v)`. -/
@[to_additive card_pow_le_addREnergy /-- **Diagonal lower bound:** the `r`-fold additive
energy is at least `#s ^ r`, witnessed by the diagonal pairs `(v, v)`. -/]
lemma card_pow_le_mulREnergy (r : ℕ) (s : Finset α) :
    #s ^ r ≤ mulREnergy r s := by
  calc #s ^ r = #(piFinset fun _ : Fin r => s) := (card_piFinset_const s r).symm
    _ ≤ mulREnergy r s := by
        unfold mulREnergy
        apply card_le_card_of_injOn (fun v => (v, v))
        · intro v hv
          exact mem_filter.2 ⟨mem_product.2 ⟨hv, hv⟩, rfl⟩
        · intro a _ b _ hab
          simpa using congrArg Prod.fst hab

@[to_additive]
lemma mulREnergy_pos (hs : s.Nonempty) : 0 < mulREnergy r s :=
  (pow_pos hs.card_pos r).trans_le (card_pow_le_mulREnergy r s)

end CommMonoid

section CommGroup

variable {α : Type*} [CommGroup α] [DecidableEq α] {r : ℕ} {s : Finset α}

/-- **Fiber bound (successor form).** The number of `(k + 1)`-tuples drawn from `s` with a
fixed product `d` is at most `#s ^ k`: the tuple is determined by its first `k` coordinates,
because the last coordinate is forced by the product equation. This is where cancellation —
the group structure — is used. -/
@[to_additive /-- **Fiber bound (successor form).** The number
of `(k + 1)`-tuples drawn from `s` with a fixed sum `d` is at most `#s ^ k`: the tuple is
determined by its first `k` coordinates, because the last coordinate is forced by the sum
equation. This is where subtraction — the group structure — is used. -/]
lemma card_piFinset_filter_prod_eq_le (k : ℕ) (s : Finset α) (d : α) :
    #{v ∈ (piFinset fun _ : Fin (k + 1) => s) | ∏ i, v i = d} ≤ #s ^ k := by
  classical
  rw [← card_piFinset_const s k]
  apply card_le_card_of_injOn (fun v => fun j : Fin k => v j.castSucc)
  · intro v hv
    have hp := mem_piFinset.1 (mem_filter.1 hv).1
    exact mem_piFinset.2 (fun j => hp j.castSucc)
  · intro a ha b hb hab
    have hsa : ∏ i, a i = d := (mem_filter.1 ha).2
    have hsb : ∏ i, b i = d := (mem_filter.1 hb).2
    have hinit : ∀ j : Fin k, a j.castSucc = b j.castSucc := fun j => congrFun hab j
    have hprod_eq : ∏ j : Fin k, a j.castSucc = ∏ j : Fin k, b j.castSucc :=
      Finset.prod_congr rfl (fun j _ => hinit j)
    have ea := Fin.prod_univ_castSucc (fun i => a i)
    have eb := Fin.prod_univ_castSucc (fun i => b i)
    rw [hsa] at ea
    rw [hsb] at eb
    have hlast : a (Fin.last k) = b (Fin.last k) := by
      have h : (∏ j : Fin k, a j.castSucc) * a (Fin.last k)
             = (∏ j : Fin k, b j.castSucc) * b (Fin.last k) := by rw [← ea, ← eb]
      rw [hprod_eq] at h
      exact mul_left_cancel h
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j; exact hinit j

/-- **Trivial upper bound:** the `r`-fold multiplicative energy is at most `#s ^ (2 * r - 1)`
for `r ≥ 1`. The `r` coordinates of `w` and the first `r - 1` of `v` are free; the last
coordinate of `v` is forced by `∏ v = ∏ w`. -/
@[to_additive /-- **Trivial upper bound:** the `r`-fold additive energy is at
most `#s ^ (2 * r - 1)` for `r ≥ 1`. The `r` coordinates of `w` and the first `r - 1` of `v`
are free; the last coordinate of `v` is forced by `∑ v = ∑ w`. -/]
lemma mulREnergy_le (hr : 1 ≤ r) (s : Finset α) :
    mulREnergy r s ≤ #s ^ (2 * r - 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold mulREnergy
  have hcard :
      #{x ∈ (piFinset fun _ : Fin (k + 1) => s) ×ˢ (piFinset fun _ : Fin (k + 1) => s) |
          ∏ i, x.1 i = ∏ i, x.2 i}
        = ∑ w ∈ (piFinset fun _ : Fin (k + 1) => s),
            #{v ∈ (piFinset fun _ : Fin (k + 1) => s) | ∏ i, v i = ∏ i, w i} := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.card_filter]
  rw [hcard]
  calc ∑ w ∈ (piFinset fun _ : Fin (k + 1) => s),
          #{v ∈ (piFinset fun _ : Fin (k + 1) => s) | ∏ i, v i = ∏ i, w i}
      ≤ ∑ _w ∈ (piFinset fun _ : Fin (k + 1) => s), #s ^ k :=
        Finset.sum_le_sum (fun w _ => card_piFinset_filter_prod_eq_le k s (∏ i, w i))
    _ = #s ^ (k + 1) * #s ^ k := by
        rw [Finset.sum_const, card_piFinset_const, smul_eq_mul]
    _ = #s ^ (2 * (k + 1) - 1) := by rw [← pow_add]; congr 1; omega

end CommGroup

end Finset
