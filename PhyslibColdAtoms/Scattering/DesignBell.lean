/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignBudget
import PhyslibColdAtoms.Scattering.ScanEvidence

/-!
# From a strip design to a fixed-count Bell test

## Overview

A single choice of flight time, width, count and phases applies to every
record. Average the jointly admitted fraction over the source. In the
Bell score and the test keep all pairs, including pairs accepted at one
station only and pairs missed at both stations. The phase and second
moment estimates can be made quadratic in the chosen width.

## Key results

* `StripDesign.joint_admission` guarantees a fraction passing both
  local filters, before detector loss.
* `StripDesign.bell` gives the corresponding excess on all pairs.
* `StripDesign.long_scores` gives the two score estimates together.
* `StripDesign.test` bounds each testing error by 5% for a count
  satisfying the explicit rate inequality.

## Hypotheses

One distinguishable pair of unit masses, unit hard sphere, ℏ = 1,
one common relative input within 10⁻⁹ of the correlated shell in L².
The setting-independent law of half total momentum is supported on
the design's allowed box. Time is at least 10⁸ and the nominal first-input
volume is at least 10⁻¹¹.
Use coherent local filters, fixed calibrated drives and phase errors
per arm, the full square-pulse ladders without further interaction or
spontaneous emission, and independent 85% detection. The test uses a
fixed count, independent identically distributed records and uniform
independent settings under both the local null and the stated alternative.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory BellLaw
noncomputable section

variable (D : StripDesign)
  (ν : Measure Space3) [IsProbabilityMeasure ν] {g : SquareIntegrable}

/-- Probability that both local filters pass, before the detectors act. -/
def jointFraction (x : SquareIntegrable) : ℝ :=
  ∫ s, pairedWeight (D.selection.joint s) x / ‖x‖ ^ 2 ∂ν

/-- Any common sector budget bounds joint admission after averaging. -/
theorem joint_of_budget {x : SquareIntegrable} {f δ ρ : ℝ} (hs : ∀ᵐ s ∂ν, D.Allowed s)
    (H : ∀ᵐ s ∂ν, D.selection.Budget s x f δ ρ) : f ≤ D.jointFraction ν x := by
  have hx := H.exists.choose_spec.positive
  have hi := D.selection.integrable_seen_fraction x ν (hs.mono fun _ h => D.overlap h) hx
  have hj : Integrable (fun s => pairedWeight (D.selection.joint s) x / ‖x‖ ^ 2) ν := by
    refine hi.mono' ((D.selection.measurable_jointWeight x).div_const _).aestronglyMeasurable ?_
    have hw (W : Set Space3) : 0 ≤ pairedWeight W x :=
      integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    filter_upwards with s
    rw [Real.norm_of_nonneg (div_nonneg (hw _) hx.le)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (add_nonneg (hw _) (hw _))) hx.le
  have h := integral_mono_ae (integrable_const (μ := ν) f) hj
    (H.mono fun _ h => (le_div_iff₀ hx).mpr h.passed)
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

/-- The floor on the probability of joint admission survives averaging
over the unobserved total momentum. -/
theorem joint_admission (he : D.Eligible) (hs : ∀ᵐ s ∂ν, D.Allowed s)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    D.admission ≤ D.jointFraction ν (sphereMeasurement D.time g) :=
  D.joint_of_budget ν hs (hs.mono fun _ h => D.budget he h hg)

private def auxiliary (h : ℝ) : ℝ := 0.3 * h + 0.0034

private lemma scan_bound {h : ℝ} (hh : 0 ≤ h) :
    margin h + (1.734 + margin h) * 0.0064 ≤
      0.08632 - 0.09195 * auxiliary h -
        (2.04355 + 0.09195 / (2 * auxiliary h)) * mismatch h := by
  have ha : 0 < auxiliary h := by unfold auxiliary; positivity
  have hm : mismatch h ≤ 2 * auxiliary h ^ 2 := by
    unfold auxiliary mismatch
    linarith only [hh, sq_nonneg h]
  have hu : 0.09195 / (2 * auxiliary h) * mismatch h ≤ 0.09195 * auxiliary h := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hm]
  rw [add_mul 2.04355]
  unfold margin auxiliary mismatch at *
  linarith only [hu, hh, sq_nonneg h]

private lemma fourth_bound :
    1.516 + 17 * mismatch D.width ≤ 4 * (moment D.width + margin D.width / 8) ∧
    0.867 ≤ 4 * (moment D.width + margin D.width / 8) := by
  unfold margin moment mismatch
  constructor <;> linarith only [D.positive, D.narrow, sq_nonneg D.width]

variable (p q : KickSetting 0)
  (he : D.Eligible) (hs : ∀ᵐ s ∂ν, D.Allowed s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)

/-- The mixed law on all nine outcomes at the four fixed phase pairs.
Only the phase is scanned on each calibrated arm. -/
def scanLaw : BellLaw :=
  D.selection.mixedBellLaw (sphereMeasurement D.time g) ν
    (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    (hs.mono fun _ h => D.overlap h) (D.budget he D.allowed_zero hg).positive

/-- The observed CHSH score is the signed sum of the four correlations
of the mixed readout, with no conditioning on detection. -/
lemma scanLaw_chsh :
    (D.scanLaw ν p q he hs hg).chsh =
      D.selection.mixedCHSH (sphereMeasurement D.time g) ν (p.scan 0)
        (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) := rfl

private lemma scan_estimate :
    let f := D.selection.fraction (sphereMeasurement D.time g) ν
    D.admission ≤ f ∧ 2 + margin D.width * f ≤ (D.scanLaw ν p q he hs hg).chsh :=
  D.selection.mixed_scan_margin p q _ ν (hs.mono fun _ h => D.overlap h)
    (hs.mono fun _ h => D.budget he h hg)
    (show 0 < auxiliary D.width by have := D.positive; unfold auxiliary; positivity)
    (margin_pos D.positive.le D.narrow).le (scan_bound D.positive.le)

/-- The all-pair guarantee for any eligible design and source law. -/
theorem bell : 2 + D.excess ≤ (D.scanLaw ν p q he hs hg).chsh := by
  obtain ⟨hf, hm⟩ := D.scan_estimate ν p q he hs hg
  rw [excess, mul_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf
    (margin_pos D.positive.le D.narrow).le)).trans hm

/-- The common seen fraction controls both the excess and the fourth
correlation in the long-flight estimate. -/
theorem long_scores :
    let Q := D.scanLaw ν p q he hs hg
    let u := D.selection.fraction (sphereMeasurement D.time g) ν
    D.admission ≤ u ∧ 2 + margin D.width * u ≤ Q.chsh ∧
      1 - 4 * (moment D.width + margin D.width / 8) * u ≤ clickProduct (Q.cell true true) := by
  obtain ⟨hf, hm⟩ := D.scan_estimate ν p q he hs hg
  have hc := D.selection.mixed_fourth p q (sphereMeasurement D.time g) ν
    (hs.mono fun _ h => D.overlap h) (hs.mono fun _ h => D.budget he h hg)
    D.fourth_bound.1 D.fourth_bound.2
  exact ⟨hf, hm, hc⟩

/-- The product test has false-alarm and miss probability at most
1/20 each. The count, bet and design are fixed before collecting data. -/
theorem test (L : BellLaw) (hl : L.IsLocal) {n : ℕ} (hn : 1536 ≤ (n : ℝ) * D.rate) :
    L.ControlsErrors (D.scanLaw ν p q he hs hg) (productReject D.bet n) := by
  obtain ⟨hf, hm, hc⟩ := D.long_scores ν p q he hs hg
  refine product_errors_of_fourth _ L hl D.bet_mem.1 D.bet_mem.2
    (D.admission_pos.le.trans hf) hm hc ?_ ?_
  · linarith only [D.bet_eq]
  · rw [show 4 * (moment D.width + margin D.width / 8) / 4 - margin D.width / 8 =
        moment D.width by ring]
    exact ((D.count_iff n).mp hn).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hf (moment_pos D.positive.le).le) (by positivity))

end
end PhyslibColdAtoms.Scattering.StripDesign
