/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScanDisagreement
import PhyslibColdAtoms.Scattering.BoostEvidence

/-!
# Fixed-count evidence at the four preset scan phases

## Overview

Use the same final product test on all pairs. The choice of four phases
is fixed by the model, with no fit to the measured records. The bound on
the fourth correlation uses both quadratures of the interference term.
Even with a moving source, 5 × 10¹⁴ pairs suffice at time 10⁹ on 901
strips. At rest the corresponding count is 2.9 × 10¹⁴.

## Key results

* `KickSelection.central_scan_test` and `KickSelection.strips_scan_test`
  use the mixed law, including one-sided events.
* `KickSelection.rest_central_test` and `KickSelection.rest_strips_test`
  use the original stationary detector laws.

## Hypotheses

Choose one test, count and flight time in advance. Each hypothesis
uses independent identically distributed records and independent fair
settings. The null has local responses with a setting-independent
hidden variable. The alternative has one pair per trial, the correlated
relative shell within the stated preparation error, a fixed drive and
phase error on each arm, and independent 85% detection. Each of the two
errors is at most 5%. These are sufficient counts and give no event rate.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory BellLaw
noncomputable section

variable (p q : KickSetting 0) (ν : Measure Space3) [IsProbabilityMeasure ν]
  (hs : ∀ᵐ s ∂ν, SmallBoost s) (L : BellLaw) (hl : L.IsLocal)
  {t : ℝ} {g : SquareIntegrable}

include hl

/-- One moving-source strip at a preselected flight time. -/
theorem central_scan_test (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (centralMixedLaw ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) hs ht hu hg)
      (productReject 0.00945 (59 * 10 ^ 16)) := by
  obtain ⟨hp, hm⟩ := central_scan_excess p q ν ht hu hg hs
  have hc := central.mixed_fourth p q (sphereMeasurement t g) ν
    (hs.mono fun _ h => central_overlap h) (hs.mono fun _ h => central_budget h ht hu hg)
    (r := 1.538) (by norm_num) (by norm_num)
  refine product_errors_of_fourth _ L hl (by norm_num) (by norm_num)
    (by linarith only [hp]) hm hc (by norm_num) ?_
  push_cast
  linarith only [hp]

/-- At time 10⁹ the source may have a spread in all three directions
and the test uses 5 × 10¹⁴ incident pairs. -/
theorem strips_scan_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (stripsMixedLaw ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) hs hg)
      (productReject 0.01085 (5 * 10 ^ 14)) := by
  obtain ⟨hp, hm⟩ := strips_scan_excess p q ν hg hs
  have hc := strips.mixed_fourth p q (sphereMeasurement 1000000000 g) ν
    (hs.mono fun _ h => strips_overlap h) (hs.mono fun _ h => strips_budget h hg)
    (r := 1.518) (by norm_num) (by norm_num)
  refine product_errors_of_fourth _ L hl (by norm_num) (by norm_num)
    (by linarith only [hp]) hm hc (by norm_num) ?_
  push_cast
  linarith only [hp]

/-- At rest the central strip uses 3.1 × 10¹⁷ incident pairs. -/
theorem rest_central_test (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (centralTrialLaw (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) ht hu hg)
      (productReject 0.0131 (31 * 10 ^ 16)) := by
  obtain ⟨hp, hm⟩ := rest_central_excess p q ht hu hg
  have h : SmallBoost 0 := by constructor <;> norm_num
  have hc := central.rest_fourth p q (sphereMeasurement t g)
    (central_overlap h) (central_budget h ht hu hg) (r := 1.538) (by norm_num) (by norm_num)
  refine product_errors_of_fourth _ L hl (by norm_num) (by norm_num)
    (by linarith only [hp]) hm hc (by norm_num) ?_
  push_cast
  linarith only [hp]

/-- At rest the 901 strips use 2.9 × 10¹⁴ incident pairs. -/
theorem rest_strips_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (phaseStripTrialLaw (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) hg)
      (productReject 0.0143 (29 * 10 ^ 13)) := by
  obtain ⟨hp, hm⟩ := rest_strips_excess p q hg
  have h : SmallBoost 0 := by constructor <;> norm_num
  have hc := strips.rest_fourth p q (sphereMeasurement 1000000000 g)
    (strips_overlap h) (strips_budget h hg) (r := 1.518) (by norm_num) (by norm_num)
  refine product_errors_of_fourth _ L hl (by norm_num) (by norm_num)
    (by linarith only [hp]) hm hc (by norm_num) ?_
  push_cast
  linarith only [hp]

end
end PhyslibColdAtoms.Scattering.KickSelection
