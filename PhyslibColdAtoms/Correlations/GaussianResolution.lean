/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian position resolution in a Hanbury Brown and Twiss measurement

## Overview

Two independent position measurements have Gaussian errors with root mean square widths
`σ` and `τ`. On a line, the ideal correlation has a peak or dip proportional to
`exp(-(x-y)²/L²)`. Averaging this factor over the two position responses replaces `L²`
by `L² + 2σ² + 2τ²` and multiplies the height or depth by `L / √(L² + 2σ² + 2τ²)`.
The factor of two on each variance comes from writing the ideal peak without a two
in the denominator of the exponent.

## Key results

* `integral_gaussianResponse`, `variance_gaussianResponse` give the normalisation and
  the mean square error of one response.
* `gaussian_hbt_two` gives the average with different resolutions.
* `gaussian_hbt` gives the width `√(L² + 4σ²)` and the contrast for equal resolutions.

## Hypotheses

The widths are positive. Each response acts independently on the full real line.
Applying the average directly to a normalised correlation assumes a constant density
over the response. For a varying density one must average the coincidence rate and
the two single rates before forming their ratio.
-/

namespace PhyslibColdAtoms.Correlations

open MeasureTheory Real

noncomputable section

/-- Gaussian position density with centre `μ` and root mean square error `σ > 0`. -/
def gaussianResponse (σ μ x : ℝ) : ℝ :=
  (√(π * (2 * σ ^ 2)))⁻¹ * exp (-(2 * σ ^ 2)⁻¹ * (x - μ) ^ 2)

/-- The response assigns nonnegative weight to every position. -/
theorem gaussianResponse_nonneg (σ μ x : ℝ) : 0 ≤ gaussianResponse σ μ x := by
  unfold gaussianResponse
  positivity

/-- The response varies continuously with position. -/
@[fun_prop]
theorem continuous_gaussianResponse (σ μ : ℝ) : Continuous (gaussianResponse σ μ) := by
  unfold gaussianResponse
  fun_prop

variable {σ τ L : ℝ}

/-- The total weight is finite for every positive resolution. -/
theorem integrable_gaussianResponse (hσ : 0 < σ) (μ : ℝ) :
    Integrable (gaussianResponse σ μ) :=
  ((integrable_exp_neg_mul_sq (show 0 < (2 * σ ^ 2)⁻¹ by positivity)).comp_sub_right μ).const_mul _

/-- Each response has total mass one. -/
theorem integral_gaussianResponse (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gaussianResponse σ μ x = 1 := by
  unfold gaussianResponse
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)),
    integral_gaussian, div_inv_eq_mul, inv_mul_cancel₀ (by positivity)]

private lemma gaussian_second_moment {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, x ^ 2 * exp (-c * x ^ 2)) = (∫ x : ℝ, exp (-c * x ^ 2)) / (2 * c) := by
  have h2 : Integrable fun x : ℝ => x ^ 2 * exp (-c * x ^ 2) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)
  have hd : ∀ x : ℝ, HasDerivAt (fun y => y * exp (-c * y ^ 2))
      (exp (-c * x ^ 2) - 2 * c * (x ^ 2 * exp (-c * x ^ 2))) x := by
    intro x
    refine ((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_mul (-c)).exp)).congr_deriv ?_
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_exp_neg_mul_sq hc).sub (h2.const_mul (2 * c))) (integrable_mul_exp_neg_mul_sq hc)
  rw [integral_sub (integrable_exp_neg_mul_sq hc) (h2.const_mul (2 * c)), integral_const_mul] at h
  rw [eq_div_iff (by positivity), mul_comm, ← sub_eq_zero.mp h]

/-- The mean square error is the variance parameter `σ²`. -/
theorem variance_gaussianResponse (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, (x - μ) ^ 2 * gaussianResponse σ μ x = σ ^ 2 := by
  unfold gaussianResponse
  simp_rw [mul_left_comm (( _ - μ) ^ 2) (√(π * (2 * σ ^ 2)))⁻¹]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun x => x ^ 2 * exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)),
    gaussian_second_moment (by positivity), integral_gaussian, div_inv_eq_mul,
    ← mul_div_assoc, inv_mul_cancel₀ (by positivity)]
  field_simp

/-- The effect of one detector. Here `w` is the squared length in the exponent. -/
theorem gaussian_hbt_one {w : ℝ} (hw : 0 < w) (hσ : 0 < σ) (a b : ℝ) :
    (∫ x, gaussianResponse σ a x * exp (-((x - b) ^ 2 / w))) =
      √w / √(w + 2 * σ ^ 2) * exp (-((a - b) ^ 2 / (w + 2 * σ ^ 2))) := by
  let v := 2 * σ ^ 2
  let c := (w + v) / (w * v)
  let m := (w * a + v * b) / (w + v)
  have hv : 0 < v := by unfold v; positivity
  have hc : 0 < c := by unfold c; positivity
  have e : (fun x => gaussianResponse σ a x * exp (-((x - b) ^ 2 / w))) = fun x =>
      ((√(π * v))⁻¹ * exp (-((a - b) ^ 2 / (w + v)))) * exp (-c * (x - m) ^ 2) := by
    funext x
    change (√(π * v))⁻¹ * exp (-v⁻¹ * (x - a) ^ 2) * exp (-((x - b) ^ 2 / w)) = _
    rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    unfold c m
    field_simp
    ring
  have f : (√(π * v))⁻¹ * √(π / c) = √w / √(w + v) := by
    rw [inv_mul_eq_div, ← Real.sqrt_div (by positivity), ← Real.sqrt_div hw.le]
    congr 1
    unfold c
    field_simp
  rw [e, integral_const_mul, integral_sub_right_eq_self (fun x => exp (-c * x ^ 2)),
    integral_gaussian, mul_right_comm, f]

/-- **Independent Gaussian responses**. The squared lengths contributed by the two
position errors add, even if the two detectors have different resolutions. -/
theorem gaussian_hbt_two (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ) (a b : ℝ) :
    (∫ x, gaussianResponse σ a x * ∫ y, gaussianResponse τ b y *
      exp (-((x - y) ^ 2 / L ^ 2))) =
    L / √(L ^ 2 + 2 * σ ^ 2 + 2 * τ ^ 2) *
      exp (-((a - b) ^ 2 / (L ^ 2 + 2 * σ ^ 2 + 2 * τ ^ 2))) := by
  have inner_eq (x : ℝ) :
      (∫ y, gaussianResponse τ b y * exp (-((x - y) ^ 2 / L ^ 2))) =
        L / √(L ^ 2 + 2 * τ ^ 2) * exp (-((x - b) ^ 2 / (L ^ 2 + 2 * τ ^ 2))) := by
    simp_rw [sub_sq_comm x]
    rw [gaussian_hbt_one (by positivity) hτ, Real.sqrt_sq hL.le]
  have sum_eq : L ^ 2 + 2 * τ ^ 2 + 2 * σ ^ 2 = L ^ 2 + 2 * σ ^ 2 + 2 * τ ^ 2 := by ring
  simp_rw [inner_eq, mul_left_comm (gaussianResponse σ a _) (L / √(L ^ 2 + 2 * τ ^ 2))]
  rw [integral_const_mul, gaussian_hbt_one (by positivity) hσ, ← mul_assoc,
    div_mul_div_cancel₀ (by positivity), sum_eq]

/-- **Equal resolutions** broaden the Gaussian peak or dip to `√(L²+4σ²)`. -/
theorem gaussian_hbt (hL : 0 < L) (hσ : 0 < σ) (a b : ℝ) :
    (∫ x, gaussianResponse σ a x * ∫ y, gaussianResponse σ b y *
      exp (-((x - y) ^ 2 / L ^ 2))) =
      L / √(L ^ 2 + 4 * σ ^ 2) * exp (-((a - b) ^ 2 / (L ^ 2 + 4 * σ ^ 2))) := by
  rw [gaussian_hbt_two hL hσ hσ,
    show L ^ 2 + 2 * σ ^ 2 + 2 * σ ^ 2 = L ^ 2 + 4 * σ ^ 2 by ring]

end

end PhyslibColdAtoms.Correlations
