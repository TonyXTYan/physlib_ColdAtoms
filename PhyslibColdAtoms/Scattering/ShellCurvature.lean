/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShellMass

/-!
# The curvature of the radial shell profile

## Overview

The reduced radial wave has momentum amplitude `b(k) = k (1 − (8k − 2)²)³`
on the shell. Both `b` and its first derivative vanish at the two endpoints.
The weighted integral of the squared amplitude and its first two derivatives
can be evaluated exactly. On changing variables to `x = 8k − 2` only the
even powers of `x` contribute.

## Key results

* `hasDerivAt_beamBase` and `hasDerivAt_beamSlope` give the derivatives on the band.
* `shell_curvature` bounds the weighted integral by 84.

## Hypotheses

The three polynomials agree with the reduced radial profile and its derivatives
on the band from one eighth to three eighths. The integral uses this band alone.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

/-- Reduced radial amplitude on the band, including the factor of momentum. -/
noncomputable def beamBase (k : ℝ) : ℝ := k * (1 - (8 * k - 2) ^ 2) ^ 3

/-- First derivative of the reduced radial amplitude on the band. -/
noncomputable def beamSlope (k : ℝ) : ℝ :=
  (1 - (8 * k - 2) ^ 2) ^ 3 - 48 * k * (8 * k - 2) * (1 - (8 * k - 2) ^ 2) ^ 2

/-- Second derivative of the reduced radial amplitude on the band. -/
noncomputable def beamCurve (k : ℝ) : ℝ :=
  -96 * (8 * k - 2) * (1 - (8 * k - 2) ^ 2) ^ 2 +
    384 * k * (1 - (8 * k - 2) ^ 2) * (5 * (8 * k - 2) ^ 2 - 1)

/-- The slope differentiates the profile including its factor of momentum. -/
theorem hasDerivAt_beamBase (k : ℝ) : HasDerivAt beamBase (beamSlope k) k := by
  have dk := hasDerivAt_id' k
  have dx := (dk.const_mul 8).sub_const 2
  refine (dk.fun_mul (((dx.fun_pow 2).const_sub 1).fun_pow 3)).congr_deriv ?_
  norm_num [beamSlope]
  ring

/-- The derivative of the slope is the curvature polynomial. -/
theorem hasDerivAt_beamSlope (k : ℝ) : HasDerivAt beamSlope (beamCurve k) k := by
  have dk := hasDerivAt_id' k
  have dx := (dk.const_mul 8).sub_const 2
  have dp := (dx.fun_pow 2).const_sub 1
  refine ((dp.fun_pow 3).fun_sub (((dk.const_mul 48).fun_mul dx).fun_mul
    (dp.fun_pow 2))).congr_deriv ?_
  norm_num [beamCurve]
  ring

/-- The curvature extends continuously to the ends of the band. -/
@[fun_prop] theorem continuous_beamCurve : Continuous beamCurve := by
  unfold beamCurve
  fun_prop

/-- There is no lower endpoint contribution from the amplitude. -/
theorem beamBase_left : beamBase (1 / 8) = 0 := by norm_num [beamBase]

/-- There is no upper endpoint contribution from the amplitude. -/
theorem beamBase_right : beamBase (3 / 8) = 0 := by norm_num [beamBase]

/-- There is no lower endpoint contribution from the slope. -/
theorem beamSlope_left : beamSlope (1 / 8) = 0 := by norm_num [beamSlope]

/-- There is no upper endpoint contribution from the slope. -/
theorem beamSlope_right : beamSlope (3 / 8) = 0 := by norm_num [beamSlope]

private noncomputable def density (k : ℝ) : ℝ :=
  k ^ 2 * beamCurve k ^ 2 + (2 + 2 * k ^ 2) * beamSlope k ^ 2 + k ^ 2 * beamBase k ^ 2

private noncomputable def scaled (x : ℝ) : ℝ := density ((x + 2) / 8)

-- Coefficients of the even part of 4096 times the density in the new variable.
private noncomputable def coeff : ℕ → ℝ
  | 0 => 2368016
  | 1 => -14250952
  | 2 => -2568863
  | 3 => 158515106
  | 4 => -256418017
  | 5 => 104619124
  | 6 => 7729295
  | 7 => 6290
  | 8 => 1
  | _ => 0

private lemma scaled_add (x : ℝ) : 2048 * (scaled x + scaled (-x)) =
    ∑ j ∈ Finset.range 9, coeff j * x ^ (2 * j) := by
  norm_num [Finset.sum_range_succ, coeff, scaled, density, beamBase, beamSlope, beamCurve]
  ring

private lemma scaled_integral :
    (∫ x in (-1 : ℝ)..1, scaled x) = 8 * (1019918539 / 12252240) := by
  have hc : Continuous scaled := by
    unfold scaled density beamBase beamSlope
    fun_prop
  have hn : Continuous (fun x : ℝ => scaled (-x)) := hc.comp continuous_neg
  have h : (∫ x in (-1 : ℝ)..1, 2048 * (scaled x + scaled (-x))) =
      ∑ j ∈ Finset.range 9, coeff j * ((1 : ℝ) ^ (2 * j + 1) - (-1) ^ (2 * j + 1)) /
        ((2 * j : ℕ) + 1 : ℝ) := by
    simp_rw [scaled_add]
    rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
      (show Continuous (fun x : ℝ => coeff i * x ^ (2 * i)) by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg scaled, neg_neg] at h
  norm_num [Finset.sum_range_succ, coeff] at h
  linarith

/-- The exact weighted integral of the amplitude, slope and curvature. -/
theorem shell_curvature_eq :
    (∫ k in (1 / 8 : ℝ)..3 / 8, k ^ 2 * beamCurve k ^ 2 +
      (2 + 2 * k ^ 2) * beamSlope k ^ 2 + k ^ 2 * beamBase k ^ 2) = 1019918539 / 12252240 := by
  change (∫ k in (1 / 8 : ℝ)..3 / 8, density k) = _
  have e (k : ℝ) : density k = scaled (8 * k - 2) := by
    unfold scaled
    rw [show (8 * k - 2 + 2) / 8 = k by ring]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_sub scaled (by norm_num : (8 : ℝ) ≠ 0) 2,
    show (8 : ℝ) * (1 / 8) - 2 = -1 by norm_num, show (8 : ℝ) * (3 / 8) - 2 = 1 by norm_num,
    scaled_integral, smul_eq_mul]
  norm_num

/-- The weighted integral is less than 84. -/
theorem shell_curvature :
    (∫ k in (1 / 8 : ℝ)..3 / 8, k ^ 2 * beamCurve k ^ 2 +
      (2 + 2 * k ^ 2) * beamSlope k ^ 2 + k ^ 2 * beamBase k ^ 2) ≤ 84 := by
  rw [shell_curvature_eq]
  norm_num

end PhyslibColdAtoms.Scattering
