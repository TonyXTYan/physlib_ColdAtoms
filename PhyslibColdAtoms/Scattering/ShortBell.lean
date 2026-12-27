/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignBell
import PhyslibColdAtoms.Scattering.ShortBudget

/-!
# Joint admission, Bell excess and power without a lower time cut

## Overview

Use the local flight error in the same four detector tables as for
long flights. A fixed comparison parameter 0.01 gives a margin whose
two main costs are quadratic in phase width and linear in flight error.
Round the coefficients outward so that their balance at full coverage
has a rational optimum. A second moment allowance of 0.371 per seen
pair reduces the fixed-count test to a single rate comparison.

## Key results

* `StripDesign.short_joint` bounds admission by both filters.
* `StripDesign.short_bell` bounds the CHSH score of the entire ensemble.
* `StripDesign.short_scores` gives the two score estimates together.
* `StripDesign.short_test` controls both errors under the short-flight rule.
* `StripDesign.short_test_of_bounds` also allows one fixed bet to
  serve a whole interval of possible flight times.

## Hypotheses

One distinguishable pair per trial, unit masses and sphere, ℏ = 1,
a common relative shell with arbitrary L² perturbation at most 10⁻⁹
and a setting-independent law of half total momentum in the allowed
box. Coherent local filters, one fixed calibration per arm, square
pulses on the full ladders, no further interactions or emission and
independent 85% detection. The flight error, margin and second moment
must meet the stated inequalities. For the test select one count in
advance. Under either hypothesis use independent identically distributed
records with independent uniform settings. The null has local responses
and a setting-independent hidden variable.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory BellLaw
noncomputable section

variable (D : StripDesign)

private lemma cost_nonneg : 0 ≤ flightCost D.width D.share := by
  have := D.positive
  have := D.share_pos
  unfold flightCost
  positivity

/-- The quadratic and inverse-cubic penalties fit the calibrated
margin with comparison parameter 0.01. -/
theorem short_scan_bound :
    D.shortMargin + (1.734 + D.shortMargin) * D.shortSingle ≤
      0.08632 - 0.09195 * 0.01 - (2.04355 + 0.09195 / (2 * 0.01)) * D.shortDefect := by
  have hx := D.cost_nonneg
  have hr : 0 ≤ D.shortSingle := by unfold shortSingle; positivity
  have hz : 1.734 + D.shortMargin ≤ 1.81 := by
    unfold shortMargin
    linarith only [hx, sq_nonneg D.width]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz hr)).trans ?_
  unfold shortMargin shortSingle shortDefect
  have hp := D.positive
  have hq := sq_nonneg D.width
  have hs := sq_nonneg (D.width - 0.038)
  ring_nf at hs ⊢
  linarith only [hx, hp, hq, hs]

/-- The short-flight product multiplier uses the 0.371 moment allowance. -/
def shortBet : ℝ := D.shortMargin / (16 * 0.371)

/-- Conditions for the fixed short-flight rate to imply the statistical
guarantee. The moment bound uses both quadratures at the fourth setting. -/
structure Ready : Prop where
  /-- Absolute discrepancy relative to nominal label volume. -/
  cost : flightCost D.width D.share ≤ 0.000008
  /-- The assigned multiplier is strictly positive. -/
  positive : 0 < D.shortMargin
  /-- Disagreement is small enough for a 0.371 second moment allowance. -/
  fourth : 1.516 + 17 * D.shortDefect ≤ 4 * (0.371 + D.shortMargin / 8)

variable (ν : Measure Space3) [IsProbabilityMeasure ν] {g : SquareIntegrable}
  (p q : KickSetting 0) (hs : ∀ᵐ s ∂ν, D.Allowed s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000)

/-- The same unconditioned mixed readout at any flight time. The source
and pulse hypotheses suffice to define it before bounding the score. -/
def observedLaw (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
    (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4)) : BellLaw :=
  D.selection.mixedBellLaw (sphereMeasurement D.time g) ν a b c d
    (hs.mono fun _ h => D.overlap h) (D.full_weight hg).1

/-- The two calibrated pulses scanned at the four preset phases. -/
def presetLaw : BellLaw :=
  D.observedLaw ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
    (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))

/-- Where both estimates apply, the two analyses have identical records. -/
theorem presetLaw_eq (he : D.Eligible) :
    D.presetLaw ν p q hs hg = D.scanLaw ν p q he hs hg := rfl

include hs hg in
/-- Joint admission on the mixed source before independent detector loss. -/
theorem short_joint (he : flightCost D.width D.share ≤ 0.000008) :
    D.shortFloor ≤ D.jointFraction ν (sphereMeasurement D.time g) :=
  D.joint_of_budget ν hs (hs.mono fun _ h => D.shortBudget he h hg)

private lemma short_estimate (he : flightCost D.width D.share ≤ 0.000008)
    (hz : 0 ≤ D.shortMargin) :
    let f := D.selection.fraction (sphereMeasurement D.time g) ν
    D.shortFloor ≤ f ∧ 2 + D.shortMargin * f ≤ (D.presetLaw ν p q hs hg).chsh :=
  D.selection.mixed_scan_margin p q _ ν (hs.mono fun _ h => D.overlap h)
    (hs.mono fun _ h => D.shortBudget he h hg) (by norm_num : (0 : ℝ) < 0.01)
    hz D.short_scan_bound

/-- Every incident pair enters this estimate, whatever the two
filters and the detectors record. -/
theorem short_bell (he : flightCost D.width D.share ≤ 0.000008)
    (hz : 0 ≤ D.shortMargin) :
    2 + D.shortExcess ≤ (D.presetLaw ν p q hs hg).chsh := by
  obtain ⟨hp, hm⟩ := D.short_estimate ν p q hs hg he hz
  rw [shortExcess, mul_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hz)).trans hm

/-- The short-flight bounds on the score and fourth correlation use
the same fraction of pairs seen by at least one filter. -/
theorem short_scores (he : flightCost D.width D.share ≤ 0.000008)
    {z v : ℝ} (hz : 0 ≤ z) (hm : z ≤ D.shortMargin)
    (hr : 1.516 + 17 * D.shortDefect ≤ 4 * (v + z / 8)) :
    let Q := D.presetLaw ν p q hs hg
    let u := D.selection.fraction (sphereMeasurement D.time g) ν
    D.shortFloor ≤ u ∧ 2 + z * u ≤ Q.chsh ∧
      1 - 4 * (v + z / 8) * u ≤ clickProduct (Q.cell true true) := by
  obtain ⟨hp, hs'⟩ := D.short_estimate ν p q hs hg he (hz.trans hm)
  have hf : 0 ≤ D.shortFloor := mul_nonneg (by norm_num) D.share_pos.le
  have ha : 0 ≤ D.shortDefect := by
    have := D.cost_nonneg
    have hw := D.positive
    unfold shortDefect
    positivity
  have hc := D.selection.mixed_fourth p q (sphereMeasurement D.time g) ν
    (hs.mono fun _ h => D.overlap h) (hs.mono fun _ h => D.shortBudget he h hg)
    hr (by linarith only [hr, ha])
  have hw := (add_le_add (le_refl (2 : ℝ)) (mul_le_mul_of_nonneg_right hm
    (hf.trans hp))).trans hs'
  exact ⟨hp, hw, hc⟩

variable (L : BellLaw) (hl : L.IsLocal) {n : ℕ}
include hl

/-- Use a common bet, count and moment allowance whenever they fit all
the designs under consideration. The actual time is fixed for the run. -/
theorem short_test_of_bounds (he : flightCost D.width D.share ≤ 0.000008)
    {z v b : ℝ} (hz : 0 ≤ z) (hm : z ≤ D.shortMargin)
    (hv : 0 ≤ v) (hr : 1.516 + 17 * D.shortDefect ≤ 4 * (v + z / 8))
    (hb : 0 < b) (hu : b < 1) (hbv : 16 * b * v ≤ z)
    (hn : 6 ≤ (n : ℝ) * b ^ 2 * (v * D.shortFloor)) :
    L.ControlsErrors (D.presetLaw ν p q hs hg) (productReject b n) := by
  obtain ⟨hp, hw, hc⟩ := D.short_scores ν p q hs hg he hz hm hr
  have hf : 0 ≤ D.shortFloor := mul_nonneg (by norm_num) D.share_pos.le
  refine product_errors_of_fourth _ L hl hb hu (hf.trans hp) hw hc ?_ ?_
  · linarith only [hbv]
  · rw [show 4 * (v + z / 8) / 4 - z / 8 = v by ring]
    exact hn.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hv)
      (by positivity))

/-- Both testing errors are at most 1/20 at the prescribed count or any
larger count selected in advance. -/
theorem short_test (H : D.Ready) (hn : 1536 ≤ (n : ℝ) * D.shortRate) :
    L.ControlsErrors (D.presetLaw ν p q hs hg) (productReject D.shortBet n) := by
  refine D.short_test_of_bounds ν p q hs hg L hl H.cost H.positive.le le_rfl
    (by norm_num : (0 : ℝ) ≤ 0.371) H.fourth ?_ ?_ ?_ ?_
  · exact div_pos H.positive (by norm_num)
  · rw [shortBet, div_lt_iff₀ (by norm_num), shortMargin]
    linarith only [D.cost_nonneg, sq_nonneg D.width]
  · exact le_of_eq (by unfold shortBet; ring)
  · rw [show (n : ℝ) * D.shortBet ^ 2 * (0.371 * D.shortFloor) = n * D.shortRate / 256 by
      unfold shortBet shortRate
      ring]
    linarith only [hn]

end
end PhyslibColdAtoms.Scattering.StripDesign
