/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShellCurvature

/-!
# Curvature of the radial amplitude with a sine factor

## Overview

For `F(k) = b(k) sin(ky)`, squaring the second derivative gives products
of different derivatives of `b`. Subtracting the derivative of
`2y sin(ky) cos(ky) (b')² − 2y² sin²(ky) b b'` leaves a sum of squares.
The subtracted term integrates to zero because the slope of the shell
profile vanishes at both ends of the band.

## Key results

* `sine_curvature` bounds the integral of the squared second derivative
  by 84, uniformly for `0 ≤ y ≤ 1`.

## Hypotheses

The amplitude is `beamBase`, the reduced radial polynomial of the shell
beam, on the interval from one eighth to three eighths. The factor
`sin(ky)` uses the radius inside the unit sphere or the boundary value
`y = 1` for the exterior wave.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

private noncomputable def sineSlope (y k : ℝ) : ℝ :=
  beamSlope k * Real.sin (k * y) + beamBase k * (Real.cos (k * y) * y)

private noncomputable def sineCurve (y k : ℝ) : ℝ :=
  (beamCurve k - y ^ 2 * beamBase k) * Real.sin (k * y) +
    2 * y * beamSlope k * Real.cos (k * y)

private noncomputable def correction (y k : ℝ) : ℝ :=
  2 * y * Real.sin (k * y) * Real.cos (k * y) * beamSlope k ^ 2 -
    2 * y ^ 2 * Real.sin (k * y) ^ 2 * beamBase k * beamSlope k

private noncomputable def squares (y k : ℝ) : ℝ :=
  Real.sin (k * y) ^ 2 * beamCurve k ^ 2 +
    y ^ 2 * (2 + 2 * Real.sin (k * y) ^ 2) * beamSlope k ^ 2 +
    y ^ 4 * Real.sin (k * y) ^ 2 * beamBase k ^ 2

private lemma sineSlope_deriv (y k : ℝ) :
    HasDerivAt (sineSlope y) (sineCurve y k) k := by
  have h := (hasDerivAt_id' k).mul_const y
  have db := hasDerivAt_beamBase k
  have ds := hasDerivAt_beamSlope k
  refine ((ds.fun_mul h.sin).fun_add (db.fun_mul (h.cos.mul_const y))).congr_deriv ?_
  unfold sineCurve
  ring

private lemma correction_deriv (y k : ℝ) :
    HasDerivAt (correction y) (sineCurve y k ^ 2 - squares y k) k := by
  have h := (hasDerivAt_id' k).mul_const y
  have db := hasDerivAt_beamBase k
  have ds := hasDerivAt_beamSlope k
  have h₁ := ((h.sin.const_mul (2 * y)).fun_mul h.cos).fun_mul (ds.fun_pow 2)
  have h₂ := (((h.sin.fun_pow 2).const_mul (2 * y ^ 2)).fun_mul db).fun_mul ds
  refine (h₁.fun_sub h₂).congr_deriv ?_
  norm_num [sineCurve, squares]
  linear_combination -2 * y ^ 2 * beamSlope k ^ 2 * Real.sin_sq_add_cos_sq (k * y)

private lemma squares_le {y k : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) :
    squares y k ≤ k ^ 2 * beamCurve k ^ 2 +
      (2 + 2 * k ^ 2) * beamSlope k ^ 2 + k ^ 2 * beamBase k ^ 2 := by
  have hs : Real.sin (k * y) ^ 2 ≤ k ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans
      (by rw [abs_of_nonneg (mul_nonneg hk hy.1)]; exact mul_le_of_le_one_right hk hy.2)) 2
  have h₁ : y ^ 2 * (2 + 2 * Real.sin (k * y) ^ 2) ≤ 2 + 2 * k ^ 2 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hy.1 hy.2)).trans (by linarith)
  have h₂ : y ^ 4 * Real.sin (k * y) ^ 2 ≤ k ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hy.1 hy.2)).trans hs
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))) (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

/-- The first two derivatives exist, the slope vanishes at both edges and the
squared curvature integrates to at most 84 throughout the unit sphere. -/
theorem sine_curvature {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    let F := fun k => beamBase k * Real.sin (k * y)
    ∃ F' F'' : ℝ → ℝ, (∀ k, HasDerivAt F (F' k) k) ∧
      (∀ k, HasDerivAt F' (F'' k) k) ∧ Continuous F'' ∧
      F' (1 / 8) = 0 ∧ F' (3 / 8) = 0 ∧
      (∫ k in (1 / 8 : ℝ)..3 / 8, F'' k ^ 2) ≤ 84 := by
  have hb : Continuous beamBase := continuous_iff_continuousAt.mpr fun k =>
    (hasDerivAt_beamBase k).continuousAt
  have hs : Continuous beamSlope := continuous_iff_continuousAt.mpr fun k =>
    (hasDerivAt_beamSlope k).continuousAt
  have hc : Continuous (sineCurve y) := by unfold sineCurve; fun_prop
  have hq : Continuous (squares y) := by unfold squares; fun_prop
  refine ⟨sineSlope y, sineCurve y, ?_, sineSlope_deriv y, hc, ?_, ?_, ?_⟩
  · intro k
    simpa only [one_mul, sineSlope] using
      (hasDerivAt_beamBase k).fun_mul ((hasDerivAt_id' k).mul_const y).sin
  · rw [sineSlope, beamSlope_left, beamBase_left]; simp
  · rw [sineSlope, beamSlope_right, beamBase_right]; simp
  · have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1 / 8) (b := 3 / 8)
      (fun k _ => correction_deriv y k)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (show Continuous (fun k => sineCurve y k ^ 2) by fun_prop) _ _)
      (hq.intervalIntegrable _ _)] at hd
    have h₀ : correction y (1 / 8) = 0 := by rw [correction, beamSlope_left]; simp
    have h₁ : correction y (3 / 8) = 0 := by rw [correction, beamSlope_right]; simp
    rw [h₀, h₁, sub_self] at hd
    rw [sub_eq_zero.mp hd]
    refine le_trans ?_ shell_curvature
    exact intervalIntegral.integral_mono_on (by norm_num) (hq.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun k hk =>
        squares_le hy (by linarith [hk.1])

end PhyslibColdAtoms.Scattering
