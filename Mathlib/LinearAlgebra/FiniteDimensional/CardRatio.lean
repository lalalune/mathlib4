/-
Copyright (c) 2026 the ArkLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib contributors
-/
module

public import Mathlib.FieldTheory.Finiteness

/-!
# Cardinality ratio of a submodule as a dimension exponent

For a finite module `V` over a finite division ring `F` and a submodule `W ≤ V`, the
cardinality ratio `#W / #V` equals `#F ^ (finrank F W - finrank F V)` as an integer power
(with a nonpositive exponent, since `finrank F W ≤ finrank F V`). This packages
`Module.card_eq_pow_finrank` for both `W` and `V` into a single ratio identity.
-/

public section

namespace Submodule

open Module

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- The cardinality ratio of a submodule is the cardinality of the base division ring raised
to the (integer) difference of the dimensions: `#W / #V = #F ^ (finrank F W - finrank F V)`
in `ℚ`. -/
theorem card_div_card_eq_zpow_finrank_sub (W : Submodule F V) [Fintype W] :
    (Fintype.card W : ℚ) / Fintype.card V
      = (Fintype.card F : ℚ) ^ ((finrank F W : ℤ) - finrank F V) := by
  have hq : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [show (Fintype.card W) = Fintype.card F ^ finrank F W from Module.card_eq_pow_finrank,
    show (Fintype.card V) = Fintype.card F ^ finrank F V from Module.card_eq_pow_finrank]
  push_cast
  rw [← zpow_natCast ((Fintype.card F : ℚ)) (finrank F W),
    ← zpow_natCast ((Fintype.card F : ℚ)) (finrank F V), ← zpow_sub₀ hq.ne']

end Submodule
