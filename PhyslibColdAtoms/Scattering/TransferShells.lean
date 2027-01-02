/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferCount

/-!
# Inverse-square sums over momentum transfers

## Overview

In three dimensions the number of sites on the boundary of a cube of
integer radius m grows quadratically in m. Every such site has distance
at least hm from the origin on the lattice of spacing h. This bounds the
sum of inverse squared distances on each shell independently of its radius.

For a general finite set, sites outside the rounded cube have distance
greater than the cut-off. Bounding those terms by the inverse square of
the cut-off allows the estimate to depend only on the number of sites,
even if their distances are unbounded across a sequence of boxes.

## Key results

* `indexCube_shell_card` counts the sites added by increasing the radius by one.
* `sum_inv_sq_indexCube` bounds the sum for any integer radius.
* `sum_inv_sq_cutoffCube` allows for rounding a physical cut-off up to a site.
* `sum_inv_sq_le` allows any finite set, with extra sites outside the cube.
* `sum_inv_sq_volume_le` and `cutoffCube_volume_le` give bounds per unit volume.

## Hypotheses

The spacing h and physical cut-off Q are positive. At the origin the
summand is defined to be zero by Lean's convention for division by zero.
This gives the sum over all nonzero transfers, including the cube corners.
For a periodic box of positive side L, the spacing is 2π/L. The bound
on the sum per unit volume assumes a bound on the number of sites divided
by (LQ)³.
-/

namespace PhyslibColdAtoms.BoxSum

/-- Every transfer of length at most Q belongs to the rounded cube,
including the origin. -/
theorem mem_cutoffCube_of_norm_le {h Q : ℝ} (hh : 0 < h) {n : Fin 3 → ℤ}
    (hn : ‖point h n‖ ≤ Q) : n ∈ cutoffCube h Q := by
  by_cases hz : n = 0
  · exact hz.symm ▸ zero_mem_cutoffCube h Q
  · exact covers_cutoffCube hh Q n hz hn

/-- The integer cube with each coordinate between −m and m inclusive. -/
def indexCube (m : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) (m : ℤ)

private lemma mem_indexCube {m : ℕ} {n : Fin 3 → ℤ} :
    n ∈ indexCube m ↔ ∀ i, |n i| ≤ (m : ℤ) := by
  simp only [indexCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

private lemma indexCube_subset (m : ℕ) : indexCube m ⊆ indexCube (m + 1) := by
  intro n hn
  refine mem_indexCube.mpr fun i => le_trans (mem_indexCube.mp hn i) ?_
  exact_mod_cast Nat.le_succ m

private lemma indexCube_card (m : ℕ) : (indexCube m).card = (2 * m + 1) ^ 3 := by
  simpa only [cutoffCube, div_one, Nat.ceil_natCast, indexCube] using cutoffCube_card 1 m

/-- **Number of sites on a cubical shell.** The shell at radius m + 1
contains the sites of the outer cube that are absent from the inner one. -/
theorem indexCube_shell_card (m : ℕ) :
    (indexCube (m + 1) \ indexCube m).card = 24 * (m + 1) ^ 2 + 2 := by
  rw [Finset.card_sdiff_of_subset (indexCube_subset m), indexCube_card, indexCube_card]
  apply Nat.sub_eq_of_eq_add
  ring

private lemma norm_point_of_notMem {h : ℝ} (hh : 0 < h) {m : ℕ} {n : Fin 3 → ℤ}
    (hn : n ∉ indexCube m) : h * ((m : ℝ) + 1) ≤ ‖point h n‖ := by
  rw [mem_indexCube] at hn
  obtain ⟨i, hi⟩ := not_forall.mp hn
  refine le_trans ?_ (PiLp.norm_apply_le (point h n) i)
  change _ ≤ ‖h * (n i : ℝ)‖
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Int.add_one_le_iff.mpr (not_le.mp hi)) hh.le

/-- Each positive-radius shell contributes at most 26/h² because its
24(m + 1)² + 2 sites are all at least h(m + 1) from the origin. -/
theorem sum_inv_sq_indexCube_shell {h : ℝ} (hh : 0 < h) (m : ℕ) :
    (∑ n ∈ indexCube (m + 1) \ indexCube m, 1 / ‖point h n‖ ^ 2) ≤ 26 / h ^ 2 := by
  refine (Finset.sum_le_card_nsmul _ _ (1 / (h * ((m : ℝ) + 1)) ^ 2) ?_).trans ?_
  · intro n hn
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (norm_point_of_notMem hh (Finset.mem_sdiff.mp hn).2) 2)
  · rw [indexCube_shell_card, nsmul_eq_mul]
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- The sum of inverse squared transfer lengths grows at most linearly
with the integer radius. The origin contributes zero. -/
theorem sum_inv_sq_indexCube {h : ℝ} (hh : 0 < h) (m : ℕ) :
    (∑ n ∈ indexCube m, 1 / ‖point h n‖ ^ 2) ≤ 26 * m / h ^ 2 := by
  induction m with
  | zero =>
    have hc : indexCube 0 = {0} := by
      ext n
      simp [mem_indexCube, funext_iff]
    simp [hc, point]
    rfl
  | succ m ih =>
    rw [← Finset.sum_sdiff (indexCube_subset m)]
    exact (add_le_add (sum_inv_sq_indexCube_shell hh m) ih).trans_eq (by push_cast; ring)

/-- **Inverse-square bound at a physical cut-off.** A rounded cube
contains at most Q/h + 1 shells, each contributing at most 26/h². -/
theorem sum_inv_sq_cutoffCube {h Q : ℝ} (hh : 0 < h) (hQ : 0 < Q) :
    (∑ n ∈ cutoffCube h Q, 1 / ‖point h n‖ ^ 2) ≤ 26 * (Q + h) / h ^ 3 := by
  refine (sum_inv_sq_indexCube hh ⌈Q / h⌉₊).trans ?_
  calc
    _ ≤ 26 * (Q / h + 1) / h ^ 2 := by
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg hQ.le hh.le)).le
    _ = _ := by field_simp

/-- **Any finite transfer set.** Inside the rounded cube the shell bound
applies. Each site outside contributes at most 1/Q². -/
theorem sum_inv_sq_le {h Q : ℝ} (hh : 0 < h) (hQ : 0 < Q) (S : Finset (Fin 3 → ℤ)) :
    (∑ n ∈ S, 1 / ‖point h n‖ ^ 2) ≤ 26 * (Q + h) / h ^ 3 + (S.card : ℝ) / Q ^ 2 := by
  rw [← Finset.sum_inter_add_sum_sdiff S (cutoffCube h Q)]
  refine add_le_add (le_trans ?_ (sum_inv_sq_cutoffCube hh hQ)) ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
  · refine (Finset.sum_le_card_nsmul _ _ (1 / Q ^ 2) ?_).trans ?_
    · intro n hn
      have hn' : Q < ‖point h n‖ := lt_of_not_ge fun he =>
        (Finset.mem_sdiff.mp hn).2 (mem_cutoffCube_of_norm_le hh he)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hQ.le hn'.le 2)
    · rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
        (sq_nonneg _)

open Real

/-- **Inverse-square sum per unit volume.** For a bound D on the
number of transfer labels per (LQ)³, the sum divided by the box volume
grows at most linearly in Q at fixed L. -/
theorem sum_inv_sq_volume_le {L Q D : ℝ} (hL : 0 < L) (hQ : 0 < Q)
    {S : Finset (Fin 3 → ℤ)} (hD : (S.card : ℝ) / (L * Q) ^ 3 ≤ D) :
    (∑ n ∈ S, 1 / ‖point (2 * π / L) n‖ ^ 2) / L ^ 3 ≤
      Q * (26 * (1 + 2 * π / (L * Q)) / (2 * π) ^ 3 + D) := by
  refine (div_le_div_of_nonneg_right (sum_inv_sq_le (div_pos two_pi_pos hL) hQ S)
    (pow_pos hL 3).le).trans ?_
  grw [← hD]
  apply le_of_eq
  field_simp

/-- The number of sites in the rounded cube per unit volume, allowing
an extra three sites in each coordinate for rounding and the origin. -/
theorem cutoffCube_volume_le {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ((cutoffCube (2 * π / L) R).card : ℝ) / L ^ 3 ≤ (R / π + 3 / L) ^ 3 := by
  have hr : R / π + 3 / L = (1 / π + 3 / (L * R)) * R := by field_simp
  rw [hr, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cutoffCube_density_bounds hL hR).2
    (pow_pos hR 3).le)
  rw [mul_pow L R, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]

end PhyslibColdAtoms.BoxSum
