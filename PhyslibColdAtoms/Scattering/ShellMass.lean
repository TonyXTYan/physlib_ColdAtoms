/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.HardSphereClock

/-!
# The exact weight of the shell beam

## Overview

In radial momentum coordinates the squared norm is the integral of
`4π k² (1 − (8k − 2)²)⁶` from `1/8` to `3/8`. With `x = 8k − 2` the limits are
`−1` and `1`. Integrating the derivative of `x (1 − x²)ⁿ` gives the moments
needed to evaluate this integral.

## Key results

* `shellBeam_packet_tight` and `shellBeam_on_band` describe the beam on its exact band.
* `shellInput_sq` gives the squared norm of the input before normalisation.
* `shellInput_sq_ge` gives a rational lower bound for estimates of relative error.

## Hypotheses

The beam is the radial momentum amplitude `shellBeam` in three dimensions.
The norm uses Lebesgue measure in momentum space.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

/-- The beam is supported on the closed band from one eighth to three eighths. -/
theorem shellBeam_packet_tight : IsPacket (1 / 8) (3 / 8) shellBeam := by
  refine ⟨by norm_num, by norm_num, shellBeam_smooth.continuous, fun K hK => ?_⟩
  change ¬ (1 / 8 ≤ ‖K‖ ∧ ‖K‖ ≤ 3 / 8) at hK
  have h₀ : 1 - (8 * ‖K‖ - 2) ^ 2 ≤ 0 := by
    rcases not_and_or.mp hK with h | h <;> nlinarith
  change ((max 0 (1 - (8 * ‖K‖ - 2) ^ 2) ^ 3 : ℝ) : ℂ) = 0
  simp [max_eq_left h₀]

/-- On the support of the beam the radial profile is a polynomial. -/
theorem shellBeam_on_band {k : ℝ} (hk : k ∈ Icc (1 / 8) (3 / 8)) (n : Direction) :
    shellBeam (k • (n : Space3)) = (((1 - (8 * k - 2) ^ 2) ^ 3 : ℝ) : ℂ) := by
  have h : 0 ≤ 1 - (8 * k - 2) ^ 2 := by nlinarith [hk.1, hk.2]
  change ((max 0 (1 - (8 * ‖k • (n : Space3)‖ - 2) ^ 2) ^ 3 : ℝ) : ℂ) = _
  rw [LongTail.norm_ray (by linarith [hk.1] : 0 < k), max_eq_right h]

private noncomputable def moment (n : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n

private lemma moment_succ (n : ℕ) :
    moment (n + 1) = (2 * (n : ℝ) + 2) * moment n / (2 * n + 3) := by
  let F (x : ℝ) := x * (1 - x ^ 2) ^ (n + 1)
  have d (x : ℝ) : HasDerivAt F
      ((2 * n + 3 : ℝ) * (1 - x ^ 2) ^ (n + 1) - (2 * n + 2) * (1 - x ^ 2) ^ n) x := by
    have hx := hasDerivAt_id' x
    refine (hx.fun_mul (((hx.fun_pow 2).const_sub 1).fun_pow (n + 1))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, pow_succ (1 - x ^ 2) n]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hl : F (-1) = 0 := by simp [F]
  have hr : F 1 = 0 := by simp [F]
  rw [hl, hr] at h
  rw [eq_div_iff (by positivity), mul_comm]
  exact sub_eq_zero.mp (h.trans (sub_self 0))

private lemma profile_moment :
    (∫ x in (-1 : ℝ)..1, (x + 2) ^ 2 * (1 - x ^ 2) ^ 6) = 124928 / 45045 := by
  have h₀ : moment 0 = 2 := by norm_num [moment]
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => -(2 / 7) * (1 - y ^ 2) ^ 7)
      (4 * x * (1 - x ^ 2) ^ 6) x := by
    refine (((((hasDerivAt_id' x).fun_pow 2).const_sub 1).fun_pow 7).const_mul (-(2 / 7))).congr_deriv ?_
    norm_num
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have ho : (∫ x in (-1 : ℝ)..1, 4 * x * (1 - x ^ 2) ^ 6) = 0 := h.trans (by norm_num)
  have e (x : ℝ) : (x + 2) ^ 2 * (1 - x ^ 2) ^ 6 =
      5 * (1 - x ^ 2) ^ 6 - (1 - x ^ 2) ^ 7 + 4 * x * (1 - x ^ 2) ^ 6 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ho, add_zero,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  change 5 * moment 6 - moment 7 = _
  rw [moment_succ 6, moment_succ 5, moment_succ 4, moment_succ 3, moment_succ 2, moment_succ 1,
    moment_succ 0, h₀]
  norm_num

/-- The radial part of the squared norm, before multiplying by the solid angle. -/
theorem shell_radial_weight :
    (∫ k in (1 / 8 : ℝ)..3 / 8, k ^ 2 * (1 - (8 * k - 2) ^ 2) ^ 6) = 244 / 45045 := by
  have e (k : ℝ) : k ^ 2 * (1 - (8 * k - 2) ^ 2) ^ 6 =
      1 / 64 * (((8 * k - 2) + 2) ^ 2 * (1 - (8 * k - 2) ^ 2) ^ 6) := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun x : ℝ => (x + 2) ^ 2 * (1 - x ^ 2) ^ 6)
      (by norm_num : (8 : ℝ) ≠ 0) 2,
    show (8 : ℝ) * (1 / 8) - 2 = -1 by norm_num, show (8 : ℝ) * (3 / 8) - 2 = 1 by norm_num,
    profile_moment, smul_eq_mul]
  norm_num

/-- The input norm includes the full solid angle and the radial Jacobian. -/
theorem shellInput_sq : ‖shellInput‖ ^ 2 = 4 * Real.pi * (244 / 45045) := by
  have h : ‖shellInput‖ ^ 2 = ∫ K, ‖shellBeam K‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [shellBeam_isPacket.memLp.coeFn_toLp] with K hK
    simp only [shellInput, hK]
  rw [h, integral_space_eq shellBeam_isPacket.integrable_norm_sq,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := Icc (1 / 8) (3 / 8)) (fun _ hk => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) hk.1)]
  · rw [← shell_radial_weight, intervalIntegral.integral_of_le (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8),
      ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun k hk => ?_
    simp only [shellBeam_on_band hk, integral_const, solidAngle_univ, smul_eq_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · intro k hk
    have he (n : Direction) : shellBeam (k • (n : Space3)) = 0 := by
      apply shellBeam_packet_tight.range
      change ‖k • (n : Space3)‖ ∉ Icc (1 / 8) (3 / 8)
      rw [LongTail.norm_ray hk.1]
      exact hk.2
    simp [he]

/-- A rational lower bound on the weight for estimating relative errors. -/
theorem shellInput_sq_ge : (68 / 1000 : ℝ) ≤ ‖shellInput‖ ^ 2 := by
  rw [shellInput_sq]
  linarith [Real.pi_gt_d2]

end PhyslibColdAtoms.Scattering
