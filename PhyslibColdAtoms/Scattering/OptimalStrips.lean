/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripPacking

/-!
# Optimal phase widths for two all-pair guarantees

## Overview

Once the count and flight time are chosen for maximum coverage, the
excess is proportional to h z/(100π + h), where z is the margin at
width h. For the product test, maximise h z²/((100π + h) v), with v
the second moment allowance. Each derivative has the sign of a
strictly decreasing polynomial on the search interval. Opposite signs
at rational endpoints locate the unique maximum without sampling a grid.

## Key results

* `StripDesign.evidenceWidth_mem` and `StripDesign.excessWidth_mem`
  enclose the optimal half-widths in radians.
* `StripDesign.rate_max` maximises the product test's guaranteed exponent.
* `StripDesign.excess_max` maximises the guaranteed CHSH excess.

## Hypotheses

All comparisons use the two quadratic bounds in `DesignGains`. They
range over every flight time from 10⁸ onwards. A physical
conclusion from either bound also needs the source and detection
hypotheses. No optimality of the physical response or among other
statistical tests is asserted.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

private def span : ℝ := 100 * Real.pi

private lemma span_pos : 0 < span := by unfold span; positivity

private def excessSlope (h : ℝ) : ℝ :=
  0.074 * span - (0.11 * span * h + (1.08 * span + 0.055) * h ^ 2 + 0.72 * h ^ 3)

private def rateSlope (h : ℝ) : ℝ :=
  0.02738 * span - (0.06105 * span * h + (0.72597 * span + 0.041218) * h ^ 2 +
    (0.05408 * span + 0.651585) * h ^ 3 + (0.864 * span + 0.00756) * h ^ 4 +
    0.576 * h ^ 5)

private lemma excessSlope_anti : StrictAntiOn excessSlope (Icc 0 0.3) := by
  intro x hx y _ hxy
  have hl := hx.1
  have hp := span_pos
  unfold excessSlope
  gcongr

private lemma rateSlope_anti : StrictAntiOn rateSlope (Icc 0 0.3) := by
  intro x hx y _ hxy
  have hl := hx.1
  have hp := span_pos
  unfold rateSlope
  gcongr

private lemma excess_root : ∃ h ∈ Icc (0.215688278758938256 : ℝ) 0.215688278758938257,
    excessSlope h = 0 := by
  apply intermediate_value_Icc' (f := excessSlope) (by norm_num)
    (by unfold excessSlope; fun_prop)
  constructor <;> unfold excessSlope span <;> linarith only [Real.pi_lt_d20, Real.pi_gt_d20]

private lemma rate_root : ∃ h ∈ Icc (0.154221774791694087 : ℝ) 0.154221774791694088,
    rateSlope h = 0 := by
  apply intermediate_value_Icc' (f := rateSlope) (by norm_num)
    (by unfold rateSlope; fun_prop)
  constructor <;> unfold rateSlope span <;> linarith only [Real.pi_lt_d20, Real.pi_gt_d20]

/-- Phase half-width maximising the guaranteed all-pair CHSH excess. -/
def excessWidth : ℝ := excess_root.choose

/-- Phase half-width minimising the sufficient count before rounding. -/
def evidenceWidth : ℝ := rate_root.choose

/-- Rational enclosure of the width for largest excess, in radians. -/
theorem excessWidth_mem : excessWidth ∈ Icc (0.215688278758938256 : ℝ) 0.215688278758938257 :=
  excess_root.choose_spec.1

/-- Rational enclosure of the width for the shortest test, in radians. -/
theorem evidenceWidth_mem :
    evidenceWidth ∈ Icc (0.154221774791694087 : ℝ) 0.154221774791694088 :=
  rate_root.choose_spec.1

private lemma excess_range : excessWidth ∈ Ioc (0 : ℝ) 0.3 :=
  ⟨by linarith only [excessWidth_mem.1], by linarith only [excessWidth_mem.2]⟩

private lemma evidence_range : evidenceWidth ∈ Ioc (0 : ℝ) 0.3 :=
  ⟨by linarith only [evidenceWidth_mem.1], by linarith only [evidenceWidth_mem.2]⟩

/-- The 101-strip design with the largest certified excess. -/
def bestExcess : StripDesign := packed excessWidth excess_range.1 excess_range.2

/-- The 101-strip design with the shortest certified test. -/
def bestEvidence : StripDesign := packed evidenceWidth evidence_range.1 evidence_range.2

private def contrast (h : ℝ) : ℝ := h * margin h / (span + h)

private def power (h : ℝ) : ℝ := h * margin h ^ 2 / ((span + h) * moment h)

private lemma deriv_margin (h : ℝ) : HasDerivAt margin (-0.055 - 0.72 * h) h := by
  have d := hasDerivAt_id' h
  convert ((d.const_mul 0.055).const_sub 0.074).sub ((d.pow 2).const_mul 0.36) using 1
  · rfl
  ring

private lemma deriv_moment (h : ℝ) : HasDerivAt moment (0.007 + 1.6 * h) h := by
  have d := hasDerivAt_id' h
  convert ((d.const_mul 0.007).const_add 0.37).add ((d.pow 2).const_mul 0.8) using 1
  · rfl
  ring

private lemma deriv_contrast {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt contrast (excessSlope h / (span + h) ^ 2) h := by
  have hp := span_pos
  have d := hasDerivAt_id' h
  convert (d.mul (deriv_margin h)).div (d.const_add span) (by dsimp; positivity) using 1
  · rfl
  simp only [Pi.mul_apply]
  unfold excessSlope margin
  ring

private lemma deriv_power {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt power (margin h * rateSlope h / ((span + h) * moment h) ^ 2) h := by
  have hp := span_pos
  have hv := moment_pos hh
  have d := hasDerivAt_id' h
  convert (d.mul ((deriv_margin h).pow 2)).div ((d.const_add span).mul (deriv_moment h))
    (by simp only [Pi.mul_apply]; positivity) using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply]
  unfold rateSlope margin moment
  ring

private lemma peak {f q : ℝ → ℝ} {u : ℝ}
    (df : ∀ y ∈ Icc (0 : ℝ) 0.3, ∃ c > 0, HasDerivAt f (c * q y) y)
    (anti : StrictAntiOn q (Icc 0 0.3)) (hu : u ∈ Icc 0 0.3) (hq : q u = 0)
    {h : ℝ} (hh : h ∈ Icc 0 0.3) (hne : h ≠ u) : f h < f u := by
  have hc : ContinuousOn f (Icc 0 0.3) := by
    intro x hx
    obtain ⟨_, _, d⟩ := df x hx
    exact d.continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with hlt | hlt
  · have hm : StrictMonoOn f (Icc 0 u) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hc.mono (Icc_subset_Icc le_rfl hu.2)) ?_
      rw [interior_Icc]
      intro x hx
      have hx' : x ∈ Icc 0 0.3 := ⟨hx.1.le, hx.2.le.trans hu.2⟩
      obtain ⟨_, hp, hder⟩ := df x hx'
      rw [hder.deriv]
      exact mul_pos hp (hq ▸ anti hx' hu hx.2 : 0 < q x)
    exact hm ⟨hh.1, hlt.le⟩ ⟨hu.1, le_rfl⟩ hlt
  · have hm : StrictAntiOn f (Icc u 0.3) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hc.mono (Icc_subset_Icc hu.1 le_rfl)) ?_
      rw [interior_Icc]
      intro x hx
      have hx' : x ∈ Icc 0 0.3 := ⟨hu.1.trans hx.1.le, hx.2.le⟩
      obtain ⟨_, hp, hder⟩ := df x hx'
      rw [hder.deriv]
      exact mul_neg_of_pos_of_neg hp (hq ▸ anti hu hx' hx.1 : q x < 0)
    exact hm ⟨le_rfl, hu.2⟩ ⟨hlt.le, hh.2⟩ hlt

private lemma contrast_peak {h : ℝ} (hh : h ∈ Icc 0 0.3) (hne : h ≠ excessWidth) :
    contrast h < contrast excessWidth := by
  refine peak ?_ excessSlope_anti ⟨excess_range.1.le, excess_range.2⟩
    excess_root.choose_spec.2 hh hne
  intro y hy
  have hl := hy.1
  have hp := span_pos
  refine ⟨1 / (span + y)^2, by positivity, ?_⟩
  rw [one_div, inv_mul_eq_div]
  exact deriv_contrast hl

private lemma power_peak {h : ℝ} (hh : h ∈ Icc 0 0.3) (hne : h ≠ evidenceWidth) :
    power h < power evidenceWidth := by
  refine peak ?_ rateSlope_anti ⟨evidence_range.1.le, evidence_range.2⟩
    rate_root.choose_spec.2 hh hne
  intro y hy
  have hl := hy.1
  have hp := span_pos
  have hv := moment_pos hl
  have hz := margin_pos hl hy.2
  refine ⟨margin y / ((span + y) * moment y)^2, by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  exact deriv_power hl

private lemma same {D E : StripDesign} (ht : D.time = E.time) (hw : D.width = E.width)
    (hr : D.radius = E.radius) : D = E := by
  cases D
  cases E
  simp only at ht hw hr
  congr

private lemma maximise (D : StripDesign) (htime : 100000000 ≤ D.time) {g f : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ Ioc 0 0.3) (hg : 0 < g D.width)
    (hf : ∀ h, f h = h * g h / (span + h))
    (hpeak : ∀ {h}, h ∈ Icc 0 0.3 → h ≠ u → f h < f u)
    (hne : D ≠ packed u hu.1 hu.2) :
    D.admission * g D.width < (packed u hu.1 hu.2).admission * g u := by
  have hw := D.positive
  have hi : 0 < 0.0448 * D.width := by positivity
  by_cases he : D.width = u
  · have hd : D.density < (packed D.width D.positive D.narrow).density := by
      refine (D.density_le htime).lt_of_ne ?_
      intro eq
      obtain ⟨hr, ht⟩ := (D.density_eq_iff htime).mp eq
      exact hne (same (ht.trans (congrArg packingTime he)) he hr)
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd hi) hg
    simpa only [admission, density, packed, he] using hm
  · have eq (h : ℝ) (ha : 0 < h) (hb : h ≤ 0.3) :
        (packed h ha hb).admission * g h = (0.0448 * 101 / 320000) * f h := by
      rw [hf]
      simp only [admission, density, packed, packingTime, Nat.cast_ofNat, span]
      rw [div_mul_eq_div_div]
      ring
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (D.density_le htime) hi.le) hg.le) ?_
    change (packed D.width D.positive D.narrow).admission * g D.width < _
    rw [eq, eq]
    exact mul_lt_mul_of_pos_left (hpeak ⟨hw.le, D.narrow⟩ he) (by norm_num)

variable (D : StripDesign) (ht : 100000000 ≤ D.time)
include ht

/-- The guarantee on S − 2 has only one maximising design. -/
theorem excess_strict (hne : D ≠ bestExcess) : D.excess < bestExcess.excess :=
  maximise D ht (g := margin) (f := contrast) excess_range
    (margin_pos D.positive.le D.narrow) (fun _ => rfl) contrast_peak hne

/-- The product-test exponent has only one maximising design. -/
theorem rate_strict (hne : D ≠ bestEvidence) : D.rate < bestEvidence.rate := by
  refine maximise D ht (g := fun h => margin h ^ 2 / moment h) (f := power)
    evidence_range (div_pos (pow_pos (margin_pos D.positive.le D.narrow) 2)
    (moment_pos D.positive.le)) ?_ power_peak hne
  intro h
  unfold power
  rw [div_mul_eq_div_div]
  ring

/-- The guaranteed all-pair excess is largest at width about 0.21569. -/
theorem excess_max : D.excess ≤ bestExcess.excess := by
  by_cases he : D = bestExcess
  · exact he ▸ le_refl _
  exact (D.excess_strict ht he).le

/-- The sufficient sample size is smallest at width about 0.15422.
This comparison is before rounding up to a whole number of pairs. -/
theorem rate_max : D.rate ≤ bestEvidence.rate := by
  by_cases he : D = bestEvidence
  · exact he ▸ le_refl _
  exact (D.rate_strict ht he).le


end
end PhyslibColdAtoms.Scattering.StripDesign
