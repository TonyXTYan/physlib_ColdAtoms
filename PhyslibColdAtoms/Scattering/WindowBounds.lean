/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidRun
import PhyslibColdAtoms.Scattering.BellMixture
import PhyslibColdAtoms.Scattering.WidthTolerance

/-!
# Uniform score bounds through the earlier time interval

## Overview

The same laboratory filters and the same test can be used throughout
the interval from time 1000 to time 2000. With one calibration per arm
the CHSH excess per pair seen by either side reaches 0.07451. Four
separate calibrations still give 0.05846. The associated bounds on
the fourth correlation allow the use of a single product multiplier
even when the distribution of the flight time is unknown.

## Key results

* `StripDesign.window_scores` controls one scan of two calibrated pulses.
* `StripDesign.separate_scores` allows a different fixed drive and phase
  error for each setting.
* `StripDesign.window_separate` certifies 1.34 trillion pairs under
  separate calibrations at any fixed time in the interval.

## Hypotheses

Unit masses, unit sphere and ℏ = 1. The common relative preparation
lies within 10⁻⁹ in L² of the correlated shell. The setting-independent
source obeys the single-strip momentum bounds at the chosen physical
width, from 96% to 100% of maximum. Fixed coherent
filters, full-ladder square pulses with no other interaction or emission
and independent 85% detection. The fixed test assumes independent
identically distributed trials and independent fair settings under
both hypotheses, with a local hidden-variable null. Every pair counts.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw
noncomputable section

variable (D : StripDesign) (hu : 0.96 ≤ D.share)
  {t : ℝ} (ht : t ∈ Icc 1000 2000)
  (ν : Measure Space3) [IsProbabilityMeasure ν]
  (hs : ∀ᵐ s ∂ν, D.Allowed s) {g : SquareIntegrable}
  (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
  (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- Observed law for four fixed calibrations, with the same physical
filter whatever the flight time. -/
def independentLaw : BellLaw :=
  D.selection.mixedBellLaw (sphereMeasurement t g) ν a b c d
    (hs.mono fun _ h => D.overlap h) ((earlyAt t ht).full_weight hg).1

include hu in
/-- Uniform lower bounds on the score and fourth correlation. The
same u controls both before averaging over possible flight times. -/
theorem window_scores (p q : KickSetting 0) :
    let Q := D.independentLaw ht ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    ∃ u : ℝ, 0.000000140359 * D.share ≤ u ∧ 2 + 0.07451 * u ≤ Q.chsh ∧
      1 - 1.5161411 * u ≤ clickProduct (Q.cell true true) := by
  have ho := hs.mono fun _ h => D.overlap h
  have H := hs.mono fun _ h => D.wide_budget hu ht h hg
  obtain ⟨hf, hz⟩ := D.selection.mixed_scan_margin p q _ ν ho H
    (τ := 0.00204) (z := 0.07451) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_, hf, hz, D.selection.mixed_fourth p q _ ν ho H (by norm_num) (by norm_num)⟩

include hu in
/-- Bounds for any four permitted pulse calibrations. -/
theorem separate_scores :
    let Q := D.independentLaw ht ν hs hg a b c d
    ∃ u : ℝ, 0.000000140359 * D.share ≤ u ∧ 2 + 0.05846 * u ≤ Q.chsh ∧
      1 - 1.7 * u ≤ clickProduct (Q.cell true true) := by
  have ho := hs.mono fun _ h => D.overlap h
  have H := hs.mono fun _ h => D.wide_budget hu ht h hg
  obtain ⟨hf, hz⟩ := D.selection.mixed_calibrated_margin _ ν a b c d ho H
    (z := 0.05846) (by norm_num) (by norm_num)
  exact ⟨_, hf, hz, D.selection.mixed_correlation_lower b d _ ν ho H.exists.choose_spec.positive⟩

/-- The same multiplier applies to narrower strips by increasing the
number of trials inversely with the fraction of the interval covered. -/
theorem shared_test (Q L : BellLaw) (hl : L.IsLocal) {n : ℕ}
    (hn : 729500000000 ≤ n * D.share)
    (h : ∃ u : ℝ, 0.000000140359 * D.share ≤ u ∧ 2 + 0.07451 * u ≤ Q.chsh ∧
      1 - 1.5161411 * u ≤ clickProduct (Q.cell true true)) :
    2 + 0.000000010458 * D.share < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01259 n) := by
  obtain ⟨u, hf, hz, hc⟩ := h
  refine ⟨by linarith only [hz, hf, D.share_pos], Q.product_errors_of_fourth L hl
    (by norm_num) (by norm_num) (by linarith only [hf, D.share_pos]) hz hc (by norm_num) ?_⟩
  linarith only [hn, mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg n)]

/-- The analogous inverse-width rule with separate calibrations. -/
theorem independent_test (Q L : BellLaw) (hl : L.IsLocal) {n : ℕ}
    (hn : 1340000000000 ≤ n * D.share)
    (h : ∃ u : ℝ, 0.000000140359 * D.share ≤ u ∧ 2 + 0.05846 * u ≤ Q.chsh ∧
      1 - 1.7 * u ≤ clickProduct (Q.cell true true)) :
    2 + 0.000000008205 * D.share < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.00874 n) := by
  obtain ⟨u, hf, hz, hc⟩ := h
  refine ⟨by linarith only [hz, hf, D.share_pos], Q.product_errors_of_correlation L hl
    (by norm_num) (by norm_num) (by linarith only [hf, D.share_pos]) hz hc (by norm_num) ?_⟩
  linarith only [hn, mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg n)]

/-- Allow four separate calibrations throughout the interval at full width. -/
theorem window_separate (hs' : ∀ᵐ s ∂ν, short.Allowed s) (L : BellLaw) (hl : L.IsLocal) :
    let Q := short.independentLaw ht ν hs' hg a b c d
    2 + 0.000000008205 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.00874 1340000000000) := by
  simpa only [short_share, mul_one] using
    short.independent_test _ L hl (n := 1340000000000) (by norm_num [short_share])
      (short.separate_scores (by norm_num [short_share]) ht ν hs' hg a b c d)

end
end PhyslibColdAtoms.Scattering.StripDesign
