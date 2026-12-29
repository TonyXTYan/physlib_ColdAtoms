/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShortBell
import PhyslibColdAtoms.Scattering.StripBenchmarks
import PhyslibColdAtoms.Scattering.SeparateCalibration

/-!
# One full strip at time 8000

## Overview

At time 8000 a single strip of phase half-width 0.025 fills the
detuning range. Its full physical width is 1/80000 in the sheared
coordinate. Both local filters pass on at least 1.3975 × 10⁻⁷ of the
pairs. Even counting all rejections and misses the CHSH excess is
above 10⁻⁸. A preselected sample of 784,865,843,860 pairs suffices
with one calibration per arm.

## Key results

* `StripDesign.short_geometry` gives the physical shear tolerance and
  compares the uniform source to the original 901-strip example.
* `StripDesign.short_run` combines admission, CHSH and both errors.
* `StripDesign.least_count` compares the sufficient-count rules for
  long flights and for localised flight error.
* `StripDesign.short_separate` allows four separate fixed calibrations.

## Hypotheses

One distinguishable pair of unit masses, unit hard sphere, ℏ = 1.
The relative input is common to all sectors and within 10⁻⁹ in L² of
the correlated shell. Both coherent filters are fixed in advance.
The setting-independent total momentum law satisfies the stated box
constraints. The full square-pulse ladders have no further interaction
or spontaneous emission. Detection is independently 85% efficient.
Fix one count and test before sampling. Both hypotheses have independent
identically distributed records with independent uniform settings.
The null is a local hidden-variable model. The least count is specific
to the analytic rules compared here and gives no production rate.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory BellLaw
noncomputable section

/-- The short strip admits 312,500 times the original shear in total
momentum. The uniform source puts exactly 1/312500 of its mass inside
the old box, with all three components still random. -/
theorem short_geometry :
    4 * short.width / short.time = 1 / 80000 ∧
    short.tolerance = 1 / 80000000 ∧
    short.tolerance = 312500 * baseline.tolerance ∧
    short.source.real boostBox = 1 / 312500 := by
  rw [short.source_boostBox (by norm_num [short])]
  norm_num [short, tolerance, baseline]

/-- The optimum satisfies every analytic hypothesis needed for the test. -/
theorem short_ready : short.Ready := by
  constructor
  · rw [short_share]
    norm_num [flightCost, short]
  · rw [short_margin]
    norm_num
  · rw [shortDefect, short_share, short_margin]
    norm_num [flightCost, short]

/-- Rational performance bounds and product multiplier before rounding. -/
theorem short_parameters :
    short.shortFloor = 0.00000013975 ∧
    short.shortExcess = 0.00000001007304458225 ∧
    short.shortBet = 72079031 / 5936000000 := by
  simp only [shortExcess, shortFloor, shortBet, short_share, short_margin]
  norm_num

/-- The smallest integer satisfying either analytic trial rule, among
designs meeting the corresponding hypotheses. The witness is the
single strip at time 8000. -/
theorem least_count :
    IsLeast {n : ℕ | ∃ D : StripDesign,
      (D.Eligible ∧ 1536 ≤ (n : ℝ) * D.rate) ∨
      (D.Ready ∧ 1536 ≤ (n : ℝ) * D.shortRate)} 784865843860 := by
  refine ⟨⟨short, Or.inr ⟨short_ready, short_count⟩⟩, ?_⟩
  rintro n ⟨D, ⟨he, hn⟩ | ⟨hr, hn⟩⟩
  · exact le_trans (by norm_num) (D.minimum_count he.1 hn)
  · exact D.short_minimum_count hr.positive.le hn

/-- The guaranteed excess at time 8000 exceeds even the best result of
the long-flight rule. This compares bounds on the same Bell score. -/
theorem long_excess_lt (D : StripDesign) (ht : 100000000 ≤ D.time) :
    D.excess < short.shortExcess := by
  have hd : D.density ≤ 101 / 100000000 := by
    refine (D.density_le ht).trans ?_
    have h : 100000000 ≤ packingTime D.width := by
      unfold packingTime
      linarith only [D.positive, Real.pi_gt_d2]
    norm_num [density, packed]
    exact div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 101) (by norm_num : (0 : ℝ) < 100000000) h
  have hf : D.admission ≤ 0.0448 * 0.3 * (101 / 100000000) := by
    have := D.positive
    rw [admission]
    exact mul_le_mul (mul_le_mul_of_nonneg_left D.narrow (by norm_num)) hd
      (div_nonneg (by positivity) D.time_pos.le) (by norm_num)
  have hz : margin D.width ≤ 0.074 := by
    unfold margin
    linarith only [D.positive, sq_nonneg D.width]
  rw [short_parameters.2.1]
  exact (mul_le_mul hf hz (margin_pos D.positive.le D.narrow).le
    (by norm_num)).trans_lt (by norm_num)

variable (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
  (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
  (L : BellLaw) (hl : L.IsLocal)
include hl

/-- The joint fraction, excess per incident pair and fixed-count test
all refer to the same mixture. The bet is given as an exact fraction. -/
theorem short_run :
    let Q := short.presetLaw ν p q hs hg
    0.00000013975 ≤ short.jointFraction ν (sphereMeasurement 8000 g) ∧
    2 + 0.00000001007304458225 ≤ Q.chsh ∧
    L.ControlsErrors Q (productReject (72079031 / 5936000000) 784865843860) := by
  rw [← short_parameters.1, ← short_parameters.2.1, ← short_parameters.2.2]
  exact ⟨short.short_joint ν hs hg short_ready.cost,
    short.short_bell ν p q hs hg short_ready.cost short_ready.positive.le,
    short.short_test ν p q hs hg L hl short_ready (by push_cast; exact short_count)⟩

/-- A concrete continuous source and the exact shell realise the result
with both drives at nominal calibration. -/
theorem short_example :
    let Q := short.presetLaw short.source (.nominal 0) (.nominal 0)
      short.source_allowed (g := shellInput) (by norm_num)
    2 + 1 / 10 ^ 8 < Q.chsh ∧
    L.ControlsErrors Q (productReject (72079031 / 5936000000) 784865843860) := by
  obtain ⟨_, hm, ht⟩ := short_run _ (.nominal 0) (.nominal 0)
    short.source_allowed (g := shellInput) (by norm_num) L hl
  exact ⟨lt_of_lt_of_le (by norm_num) hm, ht⟩

/-- For the same filter and time, tolerate a different fixed error for
each setting. Here 1.4 trillion incident pairs suffice. -/
theorem short_separate (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
    (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4)) :
    let Q := short.observedLaw ν hs hg a b c d
    2 + 0.00000000801 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.00857 1400000000000) := by
  have ho := hs.mono fun _ h => short.overlap h
  have H := hs.mono fun _ h => short.shortBudget short_ready.cost h hg
  have hb : 0.05732 + (1.734 + 0.05732) * short.shortSingle ≤
      0.0698 - 2.555 * short.shortDefect := by
    rw [shortDefect, shortSingle, short_share]
    norm_num [flightCost, short]
  obtain ⟨hp, hm⟩ := short.selection.mixed_calibrated_margin _ ν a b c d ho H
    (z := 0.05732) (by norm_num) hb
  have hc := short.selection.mixed_correlation_lower b d _ ν ho H.exists.choose_spec.positive
  rw [short_parameters.1] at hp
  refine ⟨lt_of_lt_of_le ?_ hm, product_errors_of_correlation _ L hl (by norm_num)
    (by norm_num) (by linarith only [hp]) hm hc (by norm_num) ?_⟩
  · linarith only [hp]
  · push_cast
    linarith only [hp]

end
end PhyslibColdAtoms.Scattering.StripDesign
