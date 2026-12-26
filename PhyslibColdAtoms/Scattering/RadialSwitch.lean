/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SpaceEnergy
import PhyslibColdAtoms.Scattering.SmoothSwitch

/-!
# A radial cutoff with explicit derivative bounds

## Overview

Apply a smooth switch to the squared distance from the origin, rescaled so
that the radii `a` and `b` correspond to the two ends of the switch. The
squared distance is smooth even at the origin. In three dimensions its
Laplacian is six, and its squared gradient is four times the squared radius.

## Key results

* `radialSwitch_near` and `radialSwitch_far` give the values inside and outside
  the transition region.
* `norm_fderiv_radialSwitch_le` bounds each coordinate derivative.
* `norm_laplacian_radialSwitch_le` bounds the Laplacian without a supremum.

## Hypotheses

The inner and outer radii satisfy `0 < a < b`. The function is real valued,
embedded in the complex numbers to multiply wave functions.
-/

namespace PhyslibColdAtoms.Scattering

open Laplacian
open scoped ContDiff

private noncomputable def radialParameter (a b : ℝ) (x : Space3) : ℝ :=
  3 / (b ^ 2 - a ^ 2) * (‖x‖ ^ 2 - a ^ 2)

/-- Smooth cutoff which rises from zero at radius `a` to one at radius `b`. -/
noncomputable def radialSwitch {a b : ℝ} (_ha : 0 < a) (_hab : a < b) (x : Space3) : ℂ :=
  smoothSwitch (radialParameter a b x)

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

local notation "κ" => (3 / (b ^ 2 - a ^ 2))

include ha hab in
private lemma scale_pos : 0 < κ := by
  have : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide))
  positivity

include ha hab in
private lemma parameter_far {x : Space3} (hx : b ≤ ‖x‖) : 3 ≤ radialParameter a b x := by
  have h : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide))
  calc
    3 = κ * (b ^ 2 - a ^ 2) := (div_mul_cancel₀ _ h.ne').symm
    _ ≤ radialParameter a b x := mul_le_mul_of_nonneg_left
      (sub_le_sub (pow_le_pow_left₀ (ha.trans hab).le hx 2) le_rfl) (scale_pos ha hab).le

/-- The switch is smooth even at the centre because it depends on the squared radius. -/
lemma smooth_radialSwitch : ContDiff ℝ ∞ (radialSwitch ha hab) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_smoothSwitch.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)))

/-- The switch vanishes on the closed inner ball. -/
lemma radialSwitch_near {x : Space3} (hx : ‖x‖ ≤ a) : radialSwitch ha hab x = 0 := by
  have h : radialParameter a b x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (scale_pos ha hab).le
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2))
  rw [radialSwitch, smoothSwitch_zero h, Complex.ofReal_zero]

/-- Outside the outer ball the wave is unmodified. -/
lemma radialSwitch_far {x : Space3} (hx : b ≤ ‖x‖) : radialSwitch ha hab x = 1 := by
  rw [radialSwitch, smoothSwitch_one (parameter_far ha hab hx), Complex.ofReal_one]

/-- The cutoff cannot increase the amplitude. -/
lemma norm_radialSwitch_le (x : Space3) : ‖radialSwitch ha hab x‖ ≤ 1 := by
  rw [radialSwitch, Complex.norm_real, Real.norm_of_nonneg (smoothSwitch_nonneg _)]
  exact smoothSwitch_le_one _

/-- The discarded part is no larger than the initial amplitude. -/
lemma norm_one_sub_radialSwitch_le (x : Space3) : ‖1 - radialSwitch ha hab x‖ ≤ 1 := by
  rw [radialSwitch, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (smoothSwitch_le_one _))]
  exact sub_le_self _ (smoothSwitch_nonneg _)

private lemma parameter_deriv (x : Space3) :
    HasFDerivAt (radialParameter a b) (κ • (2 • innerSL ℝ x)) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (a ^ 2)).const_mul κ

private lemma radial_deriv (x : Space3) (i : Fin 3) :
    fderiv ℝ (radialSwitch ha hab) x (axis i) =
      ((smoothSwitch' (radialParameter a b x) * (2 * κ * x i) : ℝ) : ℂ) := by
  have d := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hasDerivAt_smoothSwitch _).comp_hasFDerivAt x (parameter_deriv (a := a) (b := b) x))
  change fderiv ℝ (Complex.ofRealCLM ∘ (smoothSwitch ∘ radialParameter a b)) x (axis i) = _
  rw [d.fderiv]
  simp [axis, EuclideanSpace.inner_single_right, two_smul]
  ring

private lemma radial_deriv_two (x : Space3) (i : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (radialSwitch ha hab) y (axis i)) x (axis i) =
      ((smoothSwitch'' (radialParameter a b x) * (4 * κ ^ 2) * (x i) ^ 2 +
        smoothSwitch' (radialParameter a b x) * (2 * κ) : ℝ) : ℂ) := by
  have d := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hasDerivAt_smoothSwitch' _).comp_hasFDerivAt x (parameter_deriv (a := a) (b := b) x)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (2 * κ)))
  simp_rw [radial_deriv ha hab]
  change fderiv ℝ (Complex.ofRealCLM ∘ ((smoothSwitch' ∘ radialParameter a b) *
    fun y : Space3 => 2 * κ * EuclideanSpace.proj i y)) x (axis i) = _
  rw [d.fderiv]
  simp [axis, EuclideanSpace.inner_single_right, EuclideanSpace.proj, two_smul]
  ring

private lemma radial_laplacian (x : Space3) :
    (Δ (radialSwitch ha hab)) x =
      ((smoothSwitch'' (radialParameter a b x) * (4 * κ ^ 2 * ‖x‖ ^ 2) +
        smoothSwitch' (radialParameter a b x) * (6 * κ) : ℝ) : ℂ) := by
  rw [laplacian_axes' (smooth_radialSwitch ha hab)]
  simp_rw [radial_deriv_two ha hab]
  rw [← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- Coordinate derivatives vanish at and beyond the outer radius. -/
lemma fderiv_radialSwitch_far {x : Space3} (hx : b ≤ ‖x‖) (i : Fin 3) :
    fderiv ℝ (radialSwitch ha hab) x (axis i) = 0 := by
  rw [radial_deriv ha hab, smoothSwitch'_zero_of_three_le (parameter_far ha hab hx),
    zero_mul, Complex.ofReal_zero]

/-- The Laplacian vanishes at and beyond the outer radius. -/
lemma laplacian_radialSwitch_far {x : Space3} (hx : b ≤ ‖x‖) :
    (Δ (radialSwitch ha hab)) x = 0 := by
  have h := parameter_far ha hab hx
  rw [radial_laplacian ha hab, smoothSwitch''_zero_of_three_le h,
    smoothSwitch'_zero_of_three_le h, zero_mul, zero_mul, add_zero, Complex.ofReal_zero]

/-- A bound on each coordinate derivative at every point in space. -/
lemma norm_fderiv_radialSwitch_le (x : Space3) (i : Fin 3) :
    ‖fderiv ℝ (radialSwitch ha hab) x (axis i)‖ ≤ 2 * κ * ‖x‖ := by
  have hk := scale_pos ha hab
  rw [radial_deriv ha hab, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_smoothSwitch'_le _)).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * κ), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (by positivity)

/-- The squared coordinate contributions sum to the squared radius. -/
lemma norm_laplacian_radialSwitch_le (x : Space3) :
    ‖(Δ (radialSwitch ha hab)) x‖ ≤ 4 * κ ^ 2 * ‖x‖ ^ 2 + 6 * κ := by
  have hk := scale_pos ha hab
  rw [radial_laplacian ha hab, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * κ ^ 2 * ‖x‖ ^ 2)]
    exact mul_le_of_le_one_left (by positivity) (abs_smoothSwitch''_le_one _)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * κ)]
    exact mul_le_of_le_one_left (by positivity) (abs_smoothSwitch'_le _)

end PhyslibColdAtoms.Scattering
