/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransferCells

/-!
# Counting lattice sites in a kinetic energy interval

## Overview

In three dimensions the free kinetic energy is proportional to the
squared length of the wave vector. For a shifted lattice of spacing h,
count the sites with squared length within r of y and length at most B.
The estimate is uniform in the shift and in the centre y of the interval.

Each lattice cell has volume h³. Within a cell the length changes by
at most h, so the squared length changes by at most 3hB when h ≤ B.
The resulting spherical shell has outer radius at most 2B. Subtracting
the volumes of its two balls gives an upper bound linear in r + 3hB.

## Key results

* `cell_count_le` bounds the number of cells contained in a region of finite volume.
* `energyShell_volume_le` bounds the total cell volume of sites in the shell.
* `energyShell_card_le_of_mem` applies the radius bound only at selected sites.
* `energyShell_card_le` selects sites from a set of bounded wave vectors.

## Hypotheses

The spacing is positive, B is at least the spacing and r is nonnegative.
The set of sites is finite and the shift can be any vector. The estimate
allows zero width, repeated energies and the origin.
-/

namespace PhyslibColdAtoms.BoxSum

open MeasureTheory Metric Real Scattering

variable {h B r y : ℝ} {K : Space3} {A : Finset (Fin 3 → ℤ)}

/-- **Counting by cells.** If all points assigned to sites in A lie
in a measurable region D, the cells have total volume at most that of D. -/
theorem cell_count_le (hh : 0 < h) {D : Set Space3}
    (hm : MeasurableSet D) (hf : volume D ≠ ⊤)
    (hs : ∀ x, nearest h x ∈ A → x ∈ D) :
    h ^ 3 * (A.card : ℝ) ≤ volume.real D := by
  let u := fun q => if q ∈ A then (1 : ℝ) else 0
  have hu : HasSum u (A.card : ℝ) := by
    have hu' : HasSum u (∑ q ∈ A, u q) :=
      hasSum_sum_of_ne_finset_zero fun _ hq => ite_eq_right hq
    simpa [u] using hu'
  rw [← hu.tsum_eq, ← integral_sample hh hu.summable, ← integral_indicator_one hm]
  refine integral_mono (integrable_sample hh hu.summable)
    ((integrable_indicator_iff hm).2 (integrableOn_const hf)) fun x => ?_
  unfold sample u
  split
  · rename_i hx
    rw [Set.indicator_of_mem (hs x hx), Pi.one_apply]
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma shell_volume {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * B) (hr : 0 ≤ R) (hw : b ^ 2 - a ^ 2 ≤ 2 * R) (z : Space3) :
    volume.real (closedBall z b \ ball z a) ≤ 8 * π * B * R := by
  have h0 := ha.trans hab
  have hsub : ball z a ⊆ closedBall z b :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hab)
  rw [measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne, Measure.real,
    Measure.real, EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  have hc : b ^ 3 - a ^ 3 ≤ 6 * B * R := by
    calc
      _ ≤ 3 / 2 * b * (b ^ 2 - a ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg (b - a)) (show 0 ≤ b + 2 * a by positivity)]
      _ ≤ 3 / 2 * b * (2 * R) := by gcongr
      _ ≤ 3 / 2 * (2 * B) * (2 * R) := by gcongr
      _ = _ := by ring
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ π * 4 / 3)).trans_eq (by ring)

private lemma cell_bounds (hh : 0 < h) (hB : h ≤ B) {x : Space3}
    (hK : ‖K + point h (nearest h x)‖ ≤ B)
    (hE : |‖K + point h (nearest h x)‖ ^ 2 - y| ≤ r) :
    ‖K + x‖ ≤ 2 * B ∧ |‖K + x‖ ^ 2 - y| ≤ r + 3 * h * B := by
  let p := K + point h (nearest h x)
  have hd : |‖K + x‖ - ‖p‖| ≤ h := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show K + x - p = x - point h (nearest h x) by unfold p; abel]
    exact norm_sub_nearest_le hh x
  have hp : ‖p‖ ≤ B := hK
  have hx : ‖K + x‖ ≤ 2 * B := by linarith [(abs_le.mp hd).2]
  refine ⟨hx, (abs_sub_le _ (‖p‖ ^ 2) _).trans ?_⟩
  rw [add_comm r]
  apply add_le_add _ hE
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖K + x‖ + ‖p‖)]
  calc
    _ ≤ 3 * B * h := mul_le_mul (by linarith) hd (abs_nonneg _) (by linarith)
    _ = _ := by ring

/-- **Volume of the selected cells.** For wave vectors of length at most
B in a single squared-length interval, the bound is independent of the
centre y. The term 3hB accounts for variation within each cell. -/
theorem energyShell_volume_le (hh : 0 < h) (hB : h ≤ B) (hr : 0 ≤ r)
    (hK : ∀ q ∈ A, ‖K + point h q‖ ≤ B)
    (hE : ∀ q ∈ A, |‖K + point h q‖ ^ 2 - y| ≤ r) :
    h ^ 3 * (A.card : ℝ) ≤ 8 * π * B * (r + 3 * h * B) := by
  have h0 := hh.trans_le hB
  obtain he | ⟨q, hq⟩ := A.eq_empty_or_nonempty
  · rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  let R := r + 3 * h * B
  let a := √(y - R)
  let b := min (2 * B) (√(y + R))
  have hR : 0 ≤ R := by unfold R; positivity
  have hrR : r ≤ R := le_add_of_nonneg_right (by positivity)
  have hhq := abs_le.mp ((hE q hq).trans hrR)
  have ha : 0 ≤ a := sqrt_nonneg _
  have hab : a ≤ b := by
    refine le_trans (b := ‖K + point h q‖) (sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩)
      (le_min (by linarith [hK q hq]) (le_sqrt_of_sq_le (by linarith)))
  have hw : b ^ 2 - a ^ 2 ≤ 2 * R := by
    have hbs : b ^ 2 ≤ y + R := by
      have hy : 0 ≤ y + R := by linarith [sq_nonneg ‖K + point h q‖]
      exact (pow_le_pow_left₀ (ha.trans hab) (min_le_right _ _) 2).trans_eq (sq_sqrt hy)
    have has : y - R ≤ a ^ 2 := (sqrt_le_iff.mp (le_refl a)).2
    linarith
  refine le_trans ?_ (shell_volume ha hab (min_le_left _ _) hR hw (-K))
  refine cell_count_le hh (measurableSet_closedBall.diff measurableSet_ball)
    (measure_mono Set.sdiff_subset |>.trans_lt measure_closedBall_lt_top |>.ne) ?_
  intro x hx
  obtain ⟨hd, he⟩ := cell_bounds hh hB (hK _ hx) (hE _ hx)
  have hdist : dist x (-K) = ‖K + x‖ := by rw [dist_eq_norm, sub_neg_eq_add, add_comm]
  change |‖K + x‖ ^ 2 - y| ≤ R at he
  rw [Set.mem_sdiff, mem_closedBall, mem_ball, hdist, not_lt]
  rw [abs_le] at he
  exact ⟨le_min hd (le_sqrt_of_sq_le (by linarith)),
    sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩⟩

/-- **Counting in a squared-length interval.** Only the selected wave
vectors need a radius bound. -/
theorem energyShell_card_le_of_mem (hh : 0 < h) (hB : h ≤ B) (hr : 0 ≤ r)
    (hK : ∀ q ∈ A, |‖K + point h q‖ ^ 2 - y| ≤ r → ‖K + point h q‖ ≤ B) :
    h ^ 3 * ((A.filter fun q => |‖K + point h q‖ ^ 2 - y| ≤ r).card : ℝ) ≤
      8 * π * B * (r + 3 * h * B) := by
  exact energyShell_volume_le hh hB hr
    (fun q hq => (Finset.mem_filter.mp hq).elim (hK q))
    (fun _ hq => (Finset.mem_filter.mp hq).2)

/-- **Counting in a finite cut-off.** If every retained wave vector
has length at most B, the same estimate works for every centre y. -/
theorem energyShell_card_le (hh : 0 < h) (hB : h ≤ B) (hr : 0 ≤ r)
    (hK : ∀ q ∈ A, ‖K + point h q‖ ≤ B) :
    h ^ 3 * ((A.filter fun q => |‖K + point h q‖ ^ 2 - y| ≤ r).card : ℝ) ≤
      8 * π * B * (r + 3 * h * B) :=
  energyShell_card_le_of_mem hh hB hr fun q hq _ => hK q hq

end PhyslibColdAtoms.BoxSum
