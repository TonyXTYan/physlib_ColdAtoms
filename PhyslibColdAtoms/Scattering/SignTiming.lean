/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SignRun
import PhyslibColdAtoms.Scattering.TimeVariation

/-!
# The sign test under uncertain flight times and widths

## Overview

Keep the filters fixed. A full-width run needs 335,713,353,881 pairs
with one pulse calibration per arm or 616,115,398,312 with a separate
calibration for each setting. The time may be fixed anywhere in the
interval or redrawn independently on every pair. A single count covers
any fixed width from 96% to 100% of full width. For a known width the
count can be scaled by its reciprocal.

## Key results

* `StripDesign.sign_window` and `StripDesign.sign_window_separate`
  allow a fixed but unknown time.
* `StripDesign.sign_jitter_scaled` and `StripDesign.sign_jitter_scaled_separate`
  give the inverse-width budgets for a random flight time.
* `StripDesign.sign_jitter` and `StripDesign.sign_jitter_separate`
  give the full-width counts.
* `StripDesign.sign_tolerant` and `StripDesign.sign_tolerant_separate`
  allow a width uncertainty of 4%.
* `StripDesign.uniform_sign_example` uses continuous distributions for
  both time and total momentum.

## Hypotheses

Draw the time on [1000,2000] independently of the settings and source
with one common law. Exclude serial drift. Use distinguishable unit
masses, a unit hard sphere, ℏ = 1, a common relative input within 10⁻⁹
in L² of the shell and the allowed momentum box for the chosen width.
The coherent filters and calibrated square pulses act on the full ladders
without subsequent collisions or emission. Detection is independently
85% efficient. Choose the test and incident count before data collection.
Use independent, identically distributed pairs with independent fair
settings under the alternative and every local null. All records count.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw PhyslibQuantumMechanics.Bell
noncomputable section

variable (D : StripDesign)

private lemma shared_sign_test (Q L : BellLaw) (hl : L.IsLocal) {n : ℕ}
    (hn : 335713353881 ≤ n * D.share)
    (h : ∃ u : ℝ, 0.000000140359 * D.share ≤ u ∧ 2 + 0.07451 * u ≤ Q.chsh ∧
      1 - 1.5161411 * u ≤ clickProduct (Q.cell true true)) :
    2 + 0.000000010458 * D.share < Q.chsh ∧ L.ControlsErrors Q (signReject n) := by
  obtain ⟨u, hf, hz, hc⟩ := h
  refine ⟨by linarith only [hz, hf, D.share_pos],
    Q.sign_errors_of_fourth L hl hf (by norm_num) (v := 0.369721525) (by norm_num) hz ?_ ?_⟩
  · linarith only [hc]
  · constructor <;> linarith only [hn]

private lemma separate_sign_test (Q L : BellLaw) (hl : L.IsLocal) {n : ℕ}
    (hn : 616115398312 ≤ n * D.share)
    (h : ∃ u : ℝ, 0.000000140359 * D.share ≤ u ∧ 2 + 0.05846 * u ≤ Q.chsh ∧
      1 - 1.7 * u ≤ clickProduct (Q.cell true true)) :
    2 + 0.000000008205 * D.share < Q.chsh ∧ L.ControlsErrors Q (signReject n) := by
  obtain ⟨u, hf, hz, hc⟩ := h
  refine ⟨by linarith only [hz, hf, D.share_pos],
    Q.sign_errors_of_fourth L hl hf (by norm_num) (v := 0.4176925) (by norm_num) hz ?_ ?_⟩
  · linarith only [hc]
  · constructor <;> linarith only [hn]

variable (hu : 0.96 ≤ D.share) (μ : Measure ↥InWindow) [IsProbabilityMeasure μ]
  (ν : Measure Space3) [IsProbabilityMeasure ν] (hs : ∀ᵐ s ∂ν, D.Allowed s)
  (hs' : ∀ᵐ s ∂ν, short.Allowed s)
  {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)
  (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))
  (L : BellLaw) (hl : L.IsLocal)

include hl in
/-- Use one full-width strip at any fixed time in the interval.
The calibration on each arm is shared by the two settings. -/
theorem sign_window {t : ℝ} (ht : t ∈ InWindow) (p q : KickSetting 0) :
    let Q := earlyLaw ht ν p q hs' hg
    2 + 0.000000010458 < Q.chsh ∧ L.ControlsErrors Q (signReject 335713353881) := by
  have hu : 0.96 ≤ short.share := by norm_num [short_share]
  simpa only [short_share, mul_one, earlyLaw, independentLaw] using
    short.shared_sign_test _ L hl (n := 335713353881) (by norm_num [short_share])
      (short.window_scores hu ht ν hs' hg p q)

include hl in
/-- Full width and a fixed time, allowing four distinct calibrations. -/
theorem sign_window_separate {t : ℝ} (ht : t ∈ InWindow) :
    let Q := short.independentLaw ht ν hs' hg a b c d
    2 + 0.000000008205 < Q.chsh ∧ L.ControlsErrors Q (signReject 616115398312) := by
  have hu : 0.96 ≤ short.share := by norm_num [short_share]
  simpa only [short_share, mul_one] using
    short.separate_sign_test _ L hl (n := 616115398312) (by norm_num [short_share])
      (short.separate_scores hu ht ν hs' hg a b c d)

include hl hu in
/-- For one calibration per arm, the required count scales inversely
with the fraction of the available width used. -/
theorem sign_jitter_scaled (p q : KickSetting 0) {n : ℕ} (hn : 335713353881 ≤ n * D.share) :
    let Q := D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    2 + 0.000000010458 * D.share < Q.chsh ∧ L.ControlsErrors Q (signReject n) := by
  apply D.shared_sign_test _ L hl hn
  exact mixture_bounds _ _ _ (by norm_num) (by norm_num)
    (ae_of_all _ fun t => D.window_scores hu t.2 ν hs hg p q)

include hl hu in
/-- Inverse-width rule with a separate calibration for each setting. -/
theorem sign_jitter_scaled_separate {n : ℕ} (hn : 616115398312 ≤ n * D.share) :
    let Q := D.jitterLaw μ ν hs hg a b c d
    2 + 0.000000008205 * D.share < Q.chsh ∧ L.ControlsErrors Q (signReject n) := by
  apply D.separate_sign_test _ L hl hn
  exact mixture_bounds _ _ _ (by norm_num) (by norm_num)
    (ae_of_all _ fun t => D.separate_scores hu t.2 ν hs hg a b c d)

include hl in
/-- A random, unobserved time at full width with shared calibration. -/
theorem sign_jitter (p q : KickSetting 0) :
    let Q := short.jitterLaw μ ν hs' hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    2 + 0.000000010458 < Q.chsh ∧ L.ControlsErrors Q (signReject 335713353881) := by
  simpa only [short_share, mul_one] using
    short.sign_jitter_scaled (by norm_num [short_share]) μ ν hs' hg L hl p q
      (n := 335713353881) (by norm_num [short_share])

include hl in
/-- Full width and a random time with four fixed calibrations. -/
theorem sign_jitter_separate :
    let Q := short.jitterLaw μ ν hs' hg a b c d
    2 + 0.000000008205 < Q.chsh ∧ L.ControlsErrors Q (signReject 616115398312) := by
  simpa only [short_share, mul_one] using
    short.sign_jitter_scaled_separate (by norm_num [short_share]) μ ν hs' hg a b c d L hl
      (n := 616115398312) (by norm_num [short_share])

include hl hu in
/-- One count for all permitted widths with shared calibrations. -/
theorem sign_tolerant (p q : KickSetting 0) :
    let Q := D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    2 + 0.000000010039 < Q.chsh ∧ L.ControlsErrors Q (signReject 349701410293) := by
  obtain ⟨he, h⟩ := D.sign_jitter_scaled hu μ ν hs hg L hl p q (n := 349701410293)
    (by push_cast; linarith only [hu])
  exact ⟨lt_trans (by linarith only [hu]) he, h⟩

include hl hu in
/-- One count for all permitted widths with separate calibrations. -/
theorem sign_tolerant_separate :
    let Q := D.jitterLaw μ ν hs hg a b c d
    2 + 0.0000000078768 < Q.chsh ∧ L.ControlsErrors Q (signReject 641786873242) := by
  obtain ⟨he, h⟩ := D.sign_jitter_scaled_separate hu μ ν hs hg a b c d L hl
    (n := 641786873242) (by push_cast; linarith only [hu])
  exact ⟨lt_of_le_of_lt (by linarith only [hu]) he, h⟩

include hl in
/-- The exact shell and nominal pulses with uniform time and the
continuous momentum source realise the shared-calibration example. -/
theorem uniform_sign_example :
    let Q := short.jitterLaw uniformTime short.source short.source_allowed
      (g := shellInput) (by norm_num) (.nominal 0) (.nominal (Real.pi / 2))
      (.nominal (3 * Real.pi / 4)) (.nominal (5 * Real.pi / 4))
    2 + 0.000000010458 < Q.chsh ∧ L.ControlsErrors Q (signReject 335713353881) := by
  simpa only [KickSetting.nominal_scan] using
    sign_jitter uniformTime _ short.source_allowed (g := shellInput) (by norm_num)
      L hl (.nominal 0) (.nominal 0)

end
end PhyslibColdAtoms.Scattering.StripDesign
