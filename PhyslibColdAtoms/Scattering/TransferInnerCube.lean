/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferShells

/-!
# A lower bound on the number of retained momentum transfers

## Overview

A set that covers every nonzero transfer through Q must contain the nonzero
sites of a smaller cube. With lattice spacing h ≤ Q/4, rounding the half-width
Q/4 up to the next lattice point costs at most h in each coordinate. Even
the corners then have length at most Q.

For a periodic box of side L this gives a lower bound proportional to (LQ)³
on the number of retained sites, counting the origin once. Removing another
cube of fixed half-width R leaves a lower bound on the number of sites far
from the origin. Each of those sites has length greater than R.

## Key results

* `norm_point_le_of_mem_innerCube` bounds the length of each transfer in the
  smaller cube.
* `innerCube_subset_of_covers` places the smaller cube inside any covering
  set with the origin added.
* `density_lower_of_covers` bounds the count divided by (LQ)³ from below.
* `innerCube_sdiff_volume_lower` counts the remaining sites per unit volume
  after removing a cube through R.

## Hypotheses

All lengths and the lattice spacing are positive. The inclusion in the
covered ball uses h ≤ Q/4. For the count per unit volume use h = 2π/L.
The difference estimate needs no ordering between Q and R.
-/

namespace PhyslibColdAtoms.BoxSum

open Real

variable {h L Q R : ℝ} {S : Finset (Fin 3 → ℤ)}

/-- Every point of the rounded cube through Q/4 lies in the closed ball of
radius Q when the lattice spacing is at most Q/4. -/
theorem norm_point_le_of_mem_innerCube (hh : 0 < h) (hmesh : h ≤ Q / 4)
    {n : Fin 3 → ℤ} (hn : n ∈ cutoffCube h (Q / 4)) : ‖point h n‖ ≤ Q := by
  have hQ : 0 < Q := by linarith
  have hc (i : Fin 3) : ‖point h n i‖ ≤ Q / 2 := by
    have hi : |n i| ≤ (⌈Q / 4 / h⌉₊ : ℤ) :=
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hn i))
    change ‖h * (n i : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc
      _ ≤ h * (⌈Q / 4 / h⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hh.le
      _ ≤ h * (Q / 4 / h + 1) := mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ Q / 4 / h)).le hh.le
      _ ≤ Q / 2 := by
        rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one]
        linarith
  apply le_of_sq_le_sq _ hQ.le
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg Q]

/-- **Transfers forced by coverage.** Adding the origin once accounts for
the one point that the coverage condition may omit. -/
theorem innerCube_subset_of_covers (hh : 0 < h) (hmesh : h ≤ Q / 4)
    (hS : Covers h Q S) : cutoffCube h (Q / 4) ⊆ insert (0 : Fin 3 → ℤ) S := by
  intro n hn
  by_cases hz : n = 0
  · exact Finset.mem_insert.mpr (Or.inl hz)
  exact Finset.mem_insert_of_mem (hS n hz (norm_point_le_of_mem_innerCube hh hmesh hn))

private lemma innerCube_volume_lower (hL : 0 < L) (hQ : 0 < Q) :
    (1 / (4 * π)) ^ 3 * Q ^ 3 ≤ ((cutoffCube (2 * π / L) (Q / 4)).card : ℝ) / L ^ 3 := by
  have hd := (cutoffCube_density_bounds hL (show 0 < Q / 4 by positivity)).1
  rw [le_div_iff₀ (by positivity)] at hd ⊢
  exact le_trans (le_of_eq (by ring)) hd

/-- **Lower density of any covering set.** Count the incident site once,
including when the set already contains it. -/
theorem density_lower_of_covers (hL : 0 < L) (hQ : 0 < Q) (hh : 2 * π / L ≤ Q / 4)
    (hS : Covers (2 * π / L) Q S) :
    (1 / (4 * π)) ^ 3 ≤ ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 := by
  rw [mul_pow L Q, ← div_div _ (L ^ 3) (Q ^ 3), le_div_iff₀ (by positivity)]
  refine (innerCube_volume_lower hL hQ).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact Nat.cast_le.mpr (Finset.card_le_card
    (innerCube_subset_of_covers (div_pos two_pi_pos hL) hh hS))

/-- Lower bound per unit volume on the sites of the inner cube that lie
outside the rounded cube through R. The bound may be negative for large R. -/
theorem innerCube_sdiff_volume_lower (hL : 0 < L) (hQ : 0 < Q) (hR : 0 < R) :
    (1 / (4 * π)) ^ 3 * Q ^ 3 - (R / π + 3 / L) ^ 3 ≤
      (((cutoffCube (2 * π / L) (Q / 4) \ cutoffCube (2 * π / L) R).card : ℝ) / L ^ 3) := by
  refine (sub_le_sub (innerCube_volume_lower hL hQ) (cutoffCube_volume_le hL hR)).trans ?_
  rw [← sub_div]
  refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) (by positivity)
  exact_mod_cast Finset.card_le_card_sdiff_add_card

end PhyslibColdAtoms.BoxSum
