/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellProduct
import PhyslibColdAtoms.Scattering.BraggTrials
import PhyslibColdAtoms.Scattering.PhaseStripBell

/-!
# Sufficient incident-pair counts for two Bragg Bell tests

## Overview

For every local null and each permitted Bragg law, the false-alarm and
miss probabilities of each stated test are at most 5% separately. The
win-rate test uses the lower bound on the expectation alone. The product
test also uses the scarcity of disagreements.

At the 901-strip design time, 1.07 × 10²⁴ trials suffice for the win
rate and 1.2 × 10¹⁵ for a product using the admission bound alone. The
fourth correlation and detector efficiency sharpen the product guarantee
to 5 × 10¹⁴ incident pairs. These are three separate fixed tests.

## Key results

* `central_rate_test` and `central_product_test` give counts on the
  original interval from 10⁸ to 10⁹.
* `phaseStrip_rate_test` gives the win-rate count for 901 strips.
* `phaseStrip_admission_test` uses the double-miss bound.
* `phaseStrip_product_test` includes the fourth-setting disagreement bound.

## Hypotheses

Use one distinguishable pair per trial, equal unit masses, zero total
momentum, unit hard sphere and ℏ = 1. The incoming shell is correlated,
with absolute L² preparation error at most 10⁻⁹. Coherent filters precede
independent fair settings. The two calibrated stationary square pulses
act independently after the flight for 1600π model time units without
interaction or spontaneous emission. Detection is independently 85%
efficient on each side. The choice of test and number of trials are
fixed in advance. Both hypotheses use independent, identically distributed
trials. The results give neither necessary counts nor a source rate.
-/

namespace PhyslibColdAtoms.Scattering

open BellLaw KickSelection
noncomputable section

/-- False alarm under the local law L and miss under the alternative Q
each have probability at most 5%, with the same rejection region R. -/
def BellLaw.ControlsErrors (L Q : BellLaw) {n : ℕ} (R : Set (Fin n → Shot)) : Prop :=
  (L.trials n).real R ≤ 1/20 ∧ (Q.trials n).real Rᶜ ≤ 1/20

variable (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))
  {t : ℝ} {g : SquareIntegrable}

private lemma central_admission (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement t g
    0 < ‖x‖ ^ 2 ∧ (48 / 10 ^ 16) / 0.07 ≤ pairedWeight central.labels x / ‖x‖ ^ 2 := by
  let x := sphereMeasurement t g
  obtain ⟨hw, _, hn⟩ := kickWindow_pair ht hu hg
  have hx : 0 < ‖x‖ ^ 2 := by
    linarith only [hw, kickWeight_add_outside x, kickOutside_nonneg x]
  exact ⟨hx, div_le_div₀ (le_trans (by norm_num) hw) hw hx hn⟩

/-- The law at one fixed time in the original flight interval, with the central strip only. -/
def centralTrialLaw (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  central.bellLaw a b c d (sphereMeasurement t g) (central_admission ht hu hg).1

/-- The full trial law for all 901 strips at the design time. -/
def phaseStripTrialLaw (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) : BellLaw :=
  strips.bellLaw a b c d (sphereMeasurement 1000000000 g) (phaseWindow_admission hg).1

variable (L : BellLaw) (hl : L.IsLocal)
include hl

/-- With a guaranteed excess 4 × 10⁻¹⁵, the fixed win-rate test needs at
most 24 × 10³⁰ independent trials to attain the two error bounds. -/
theorem central_rate_test (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (centralTrialLaw a b c d ht hu hg) (rateReject (4 / 10 ^ 15) (24 * 10 ^ 30)) :=
  rate_errors_le_twentieth _ L hl (by norm_num) (everyBraggPair a b c d ht hu hg).2.le
    (by norm_num)

/-- The central-strip product with b = 0.00875 controls both errors
at 2.7 × 10¹⁸ incident pairs throughout the original flight interval. -/
theorem central_product_test (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (centralTrialLaw a b c d ht hu hg) (productReject 0.00875 (27 * 10 ^ 17)) := by
  let x := sphereMeasurement t g
  obtain ⟨hx, hp⟩ := central_admission ht hu hg
  obtain ⟨_, hd, _⟩ := kickWindow_pair ht hu hg
  have hs := central.chsh_margin a b c d x hx (δ := 0.004) hd
  have hc : 2 ≤ central.chsh a b c d x := by linarith only [hs, hp]
  refine ⟨L.product_false_alarm (by norm_num) (by norm_num) hl _,
    product_power _ (by norm_num) (by norm_num) ?_ (central.change_sq_bound a b c d x hx hc) ?_⟩
  · change 2 + _ ≤ central.chsh a b c d x
    linarith only [hs, hp]
  · push_cast
    linarith only [hp]

/-- For 901 strips the win-rate test at the proved excess 1.9 × 10⁻¹¹
controls both errors at 1.07 × 10²⁴ independent trials. -/
theorem phaseStrip_rate_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (phaseStripTrialLaw a b c d hg) (rateReject (19 / 10 ^ 12) (107 * 10 ^ 22)) :=
  rate_errors_le_twentieth _ L hl (by norm_num) (everyPhaseStripPair a b c d hg).2.le (by norm_num)

/-- The admission bound alone suffices for 1.2 × 10¹⁵ trials in the
product test. The factor uses one sixteenth of the admitted excess. -/
theorem phaseStrip_admission_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (phaseStripTrialLaw a b c d hg)
      (productReject (0.0695445 / 16) (12 * 10 ^ 14)) := by
  let x := sphereMeasurement 1000000000 g
  obtain ⟨hx, hp, _⟩ := phaseWindow_admission hg
  obtain ⟨_, hd, _⟩ := phaseWindow_pair hg
  have hs := strips.chsh_margin a b c d x hx (δ := 0.0001) hd
  refine ⟨L.product_false_alarm (by norm_num) (by norm_num) hl _,
    product_miss_le_twentieth _ (by norm_num) (by norm_num) ?_
      (strips.bellLaw_double_miss a b c d x hx) ?_⟩
  · change 2 + _ ≤ strips.chsh a b c d x
    linarith only [hs]
  · change 6 ≤ _ * (pairedWeight phaseWindow x / ‖x‖ ^ 2)
    push_cast
    linarith only [hp]

/-- Taking the fourth correlation into account, the 901-strip product
with b = 0.0102 controls both errors at 5 × 10¹⁴ incident pairs. -/
theorem phaseStrip_product_test (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    L.ControlsErrors (phaseStripTrialLaw a b c d hg) (productReject 0.0102 (5 * 10 ^ 14)) := by
  let x := sphereMeasurement 1000000000 g
  obtain ⟨hx, hp, _⟩ := phaseWindow_admission hg
  obtain ⟨_, hd, _⟩ := phaseWindow_pair hg
  have hs := strips.chsh_margin a b c d x hx (δ := 0.0001) hd
  have hc : 2 ≤ strips.chsh a b c d x := le_trans (by norm_num) (everyPhaseStripPair a b c d hg).2.le
  refine ⟨L.product_false_alarm (by norm_num) (by norm_num) hl _,
    product_power _ (by norm_num) (by norm_num) ?_ (strips.change_sq_bound a b c d x hx hc) ?_⟩
  · change 2 + _ ≤ strips.chsh a b c d x
    change 275 / 10 ^ 12 < pairedWeight strips.labels x / ‖x‖ ^ 2 at hp
    linarith only [hs, hp]
  · change 275 / 10 ^ 12 < pairedWeight strips.labels x / ‖x‖ ^ 2 at hp
    push_cast
    linarith only [hp]

end
end PhyslibColdAtoms.Scattering
