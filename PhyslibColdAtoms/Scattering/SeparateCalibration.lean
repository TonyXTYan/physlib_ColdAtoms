/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScanContrast
import PhyslibColdAtoms.Scattering.BoostEvidence

/-!
# Separate calibrations at the four phases

## Overview

The smaller one-sided cost needs only the calibration of the pulse
on the arm that passes. Retain the earlier bound on the joint term
and the earlier fourth-setting disagreement estimate. This isolates
the gain that remains without a common calibration across phases.

## Key results

* `KickSelection.mixed_calibrated_margin` uses separate pulse bounds.
* `KickSelection.central_calibrated_test` and
  `KickSelection.strips_calibrated_test` give both the all-pair
  excess and fixed-count tests with momentum spread.

## Hypotheses

Each of the four settings has its own fixed drive and phase error
inside the calibration tolerance. Each trial uses the same source law
in the allowed momentum box, common relative input, unit hard sphere,
coherent filters and independent 85% detection. For the tests, choose
a single setting family, flight time and count in advance. The records
are independent and identically distributed with uniform independent
settings under both the local null and the stated alternative.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory BellLaw
noncomputable section

variable (S : KickSelection) (x : SquareIntegrable) (ν : Measure Space3)
  [IsProbabilityMeasure ν] (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))

/-- A calibrated one-sided penalty and a joint estimate allowing
independent calibration errors on the four settings. -/
theorem mixed_calibrated_margin {f δ ρ z : ℝ} (ho : ∀ᵐ s ∂ν, S.Overlap s)
    (H : ∀ᵐ s ∂ν, S.Budget s x f δ ρ) (hz : 0 ≤ z)
    (hm : z + (1.734 + z) * ρ ≤ 0.0698 - 2.555 * δ) :
    f ≤ S.fraction x ν ∧ 2 + z * S.fraction x ν ≤ S.mixedCHSH x ν a b c d := by
  refine S.mixed_excess x ν a b c d ho H.exists.choose_spec.positive ?_
  filter_upwards [ho, H] with s hs h
  exact ⟨S.seen_fraction s x h, S.boost_calibrated_margin s x a b c d hs h hz hm⟩

variable (hs : ∀ᵐ s ∂ν, SmallBoost s) (L : BellLaw) (hl : L.IsLocal)
  {t : ℝ} {g : SquareIntegrable}
include hl

/-- A central-strip excess above 1.35 × 10⁻¹⁴ with each testing error
at most 5% for 1.07 × 10¹⁸ incident pairs. -/
theorem central_calibrated_test (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    2 + 135 / 10 ^ 16 < central.mixedCHSH (sphereMeasurement t g) ν a b c d ∧
    L.ControlsErrors (centralMixedLaw ν a b c d hs ht hu hg)
      (productReject 0.00667 (107 * 10 ^ 16)) := by
  have ho := hs.mono fun _ h => central_overlap h
  have H := hs.mono fun _ h => central_budget h ht hu hg
  obtain ⟨hp, hm⟩ := central.mixed_calibrated_margin _ ν a b c d ho H
    (z := 0.0448) (by norm_num) (by norm_num)
  have hc := central.mixed_correlation_lower b d _ ν ho H.exists.choose_spec.positive
  refine ⟨by linarith only [hp, hm], product_errors_of_correlation _ L hl (by norm_num)
    (by norm_num) (by linarith only [hp]) hm hc (by norm_num) ?_⟩
  push_cast
  linarith only [hp]

/-- With all 901 strips at time 10⁹, an excess above 1.36 × 10⁻¹¹.
The two testing errors are each at most 5% for 9.6 × 10¹⁴ incident pairs. -/
theorem strips_calibrated_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    2 + 136 / 10 ^ 13 < strips.mixedCHSH (sphereMeasurement 1000000000 g) ν a b c d ∧
    L.ControlsErrors (stripsMixedLaw ν a b c d hs hg)
      (productReject 0.00738 (96 * 10 ^ 13)) := by
  have ho := hs.mono fun _ h => strips_overlap h
  have H := hs.mono fun _ h => strips_budget h hg
  obtain ⟨hp, hm⟩ := strips.mixed_calibrated_margin _ ν a b c d ho H
    (z := 0.0495) (by norm_num) (by norm_num)
  have hc := strips.mixed_correlation_lower b d _ ν ho H.exists.choose_spec.positive
  refine ⟨by linarith only [hp, hm], product_errors_of_correlation _ L hl (by norm_num)
    (by norm_num) (by linarith only [hp]) hm hc (by norm_num) ?_⟩
  push_cast
  linarith only [hp]

end
end PhyslibColdAtoms.Scattering.KickSelection
