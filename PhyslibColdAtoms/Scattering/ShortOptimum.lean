/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripSettling

/-!
# Joint optimum of the short-flight bounds

## Overview

A single strip can fill the detuning interval. At full coverage the
phase penalty grows quadratically with the residual phase half-width h
and the flight penalty decreases as 1/h³. Their sum has a unique minimum
at h = 0.025. Reducing the coverage can lower the flight cost, but the
resulting gain in margin cannot compensate for the lost volume in either
the all-pair excess bound or the product test's rate bound.

## Key results

* `StripDesign.short` uses one strip at time 8000.
* `StripDesign.shortExcess_eq_iff` and `StripDesign.shortRate_eq_iff`
  identify the unique maximiser of each bound.
* `StripDesign.short_minimum_count` gives the least number of trials
  meeting this particular sufficient count rule across all designs.
* `StripDesign.short_count` checks that the optimum meets that rule.

## Hypotheses

The comparison covers symmetric collections of full turns with common
phase half-width in (0, 0.3] and the whole selection inside the pulse's
detuning interval. The rate comparison requires a nonnegative margin.
These are extrema of explicit analytic bounds. They impose no lower
limit on the number of trials needed by other tests. Applying the
bounds to a detector experiment requires the corresponding weight and
measurement estimates.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

noncomputable section

/-- One strip filling the detuning interval, with phase half-width 0.025. -/
def short : StripDesign where
  time := 8000
  width := 0.025
  radius := 0
  positive := by norm_num
  narrow := by norm_num
  fits := by norm_num

variable (D : StripDesign)

/-- Analytic margin per seen pair, with the phase and flight costs deducted. -/
def shortMargin : ℝ :=
  0.0736 - 1.4592 * D.width ^ 2 - 95 * flightCost D.width D.share

/-- Joint admission floor for the short-flight comparison. -/
def shortFloor : ℝ := (13975 / 10 ^ 11) * D.share

/-- All-pair excess bound obtained by multiplying the two factors. -/
def shortExcess : ℝ := D.shortFloor * D.shortMargin

/-- Rate in the sufficient trial inequality for the product test.
Its statistical use requires positive margin. -/
def shortRate : ℝ := D.shortFloor * D.shortMargin ^ 2 / 0.371

/-- The selected single strip covers the whole detuning interval. -/
theorem short_share : short.share = 1 :=
  short.share_eq_iff.mpr (by norm_num [short])

/-- Exact margin for the selected single strip. -/
theorem short_margin : short.shortMargin = 0.072079031 := by
  rw [shortMargin, short_share]
  norm_num [flightCost, short]

/-- The optimum reaches the sufficient trial threshold at this count. -/
theorem short_count : 1536 ≤ (784865843860 : ℝ) * short.shortRate := by
  rw [shortRate, shortFloor, short_share, short_margin]
  norm_num

private lemma eq_short (hu : D.share = 1) (hw : D.width = 0.025) : D = short := by
  obtain ⟨hr, ht⟩ := D.share_eq_iff.mp hu
  rw [hw] at ht
  cases D
  rw [short, StripDesign.mk.injEq]
  exact ⟨ht.trans (by norm_num), hw, hr⟩

-- At full coverage the excess of the phase and flight penalty over
-- 0.00152 factors as a square times a strictly positive function.
private def widthLoss (h : ℝ) : ℝ :=
  (h - 0.025) ^ 2 * (1.4592 * h ^ 3 + 0.07296 * h ^ 2 + 0.001216 * h + 0.0000152) / h ^ 3

private lemma widthLoss_eq {h : ℝ} (hp : 0 < h) :
    widthLoss h = 1.4592 * h ^ 2 + 0.0000000095 / h ^ 3 - 0.00152 := by
  unfold widthLoss
  field_simp
  ring

-- The linear upper bound in the share has a nonnegative remainder.
-- It can vanish only if both the coverage and the width are optimal.
private lemma strict_margin (hne : D ≠ short) :
    D.shortMargin < 0.072079031 + 0.00304 * (1 - D.share) := by
  have hu := D.share_pos
  have hw := D.positive
  have he : 0.072079031 + 0.00304 * (1 - D.share) - D.shortMargin =
      1.4592 * D.width ^ 2 * (1 - D.share ^ 2) + 0.00152 * (1 - D.share) ^ 2 +
        D.share ^ 2 * widthLoss D.width + 0.000000969 * (1 - D.share) / D.share := by
    rw [shortMargin, flightCost, widthLoss_eq hw]
    field_simp
    ring
  rw [← sub_pos, he]
  have hc : 0 ≤ 1 - D.share ^ 2 := sub_nonneg.mpr (pow_le_one₀ hu.le D.share_le)
  rcases lt_or_eq_of_le D.share_le with hl | hl
  · have hd := sub_pos.mpr hl
    unfold widthLoss
    positivity
  · have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hne (D.eq_short hl h)))
    have hd := sub_nonneg.mpr D.share_le
    unfold widthLoss
    positivity

private lemma strict_excess (hne : D ≠ short) : D.shortExcess < short.shortExcess := by
  have h := mul_lt_mul_of_pos_left (D.strict_margin hne) D.share_pos
  have h₁ : 0 ≤ 0.072079031 - 0.00304 * D.share := by linarith only [D.share_le]
  have h₂ := mul_nonneg (sub_nonneg.mpr D.share_le) h₁
  rw [shortExcess, shortExcess, shortFloor, shortFloor, short_share, short_margin]
  linarith only [h, h₂]

private lemma strict_rate (hz : 0 ≤ D.shortMargin) (hne : D ≠ short) :
    D.shortRate < short.shortRate := by
  have h := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (D.strict_margin hne) hz (by norm_num : (2 : ℕ) ≠ 0)) D.share_pos
  have h₁ : 0 ≤ 0.072079031 ^ 2 - 2 * 0.072079031 * 0.00304 * D.share -
      0.00304 ^ 2 * D.share * (1 - D.share) := by
    linarith only [D.share_le, sq_nonneg D.share]
  have h₂ := mul_nonneg (sub_nonneg.mpr D.share_le) h₁
  rw [shortRate, shortRate, shortFloor, shortFloor, short_share, short_margin,
    div_lt_div_iff_of_pos_right (by norm_num)]
  linarith only [h, h₂]

/-- Across all allowed flight times, strip half-widths and turn counts,
the short single strip maximises this all-pair excess bound. -/
theorem shortExcess_le : D.shortExcess ≤ short.shortExcess := by
  rcases eq_or_ne D short with h | h
  · rw [h]
  · exact (D.strict_excess h).le

/-- No other design reaches the same excess bound. -/
theorem shortExcess_eq_iff : D.shortExcess = short.shortExcess ↔ D = short := by
  refine ⟨fun he => ?_, fun h => by rw [h]⟩
  by_contra hn
  exact (D.strict_excess hn).ne he

/-- For designs with a nonnegative margin, the same single strip
maximises the rate bound for the product test. -/
theorem shortRate_le (hz : 0 ≤ D.shortMargin) : D.shortRate ≤ short.shortRate := by
  rcases eq_or_ne D short with h | h
  · rw [h]
  · exact (D.strict_rate hz h).le

/-- The optimum of the continuous rate bound is unique, even though
rounding up to whole trials may produce ties. -/
theorem shortRate_eq_iff (hz : 0 ≤ D.shortMargin) :
    D.shortRate = short.shortRate ↔ D = short := by
  refine ⟨fun he => ?_, fun h => by rw [h]⟩
  by_contra hn
  exact (D.strict_rate hz hn).ne he

/-- Any design with nonnegative margin meeting this sufficient count
rule requires at least 784,865,843,860 trials under that rule. -/
theorem short_minimum_count (hz : 0 ≤ D.shortMargin) {n : ℕ}
    (hn : 1536 ≤ (n : ℝ) * D.shortRate) : 784865843860 ≤ n := by
  by_contra h
  have h₀ : n ≤ 784865843859 := by omega
  have h₁ : (n : ℝ) ≤ 784865843859 := by exact_mod_cast h₀
  have h₂ : 0 ≤ short.shortRate := by
    rw [shortRate, shortFloor, short_share, short_margin]
    norm_num
  have he := hn.trans ((mul_le_mul_of_nonneg_left (D.shortRate_le hz)
    (Nat.cast_nonneg n)).trans (mul_le_mul_of_nonneg_right h₁ h₂))
  rw [shortRate, shortFloor, short_share, short_margin] at he
  norm_num at he

end

end PhyslibColdAtoms.Scattering.StripDesign
