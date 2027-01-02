/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth switch with bounded slope and curvature

## Overview

Average a smooth increasing step over a moving interval of length one, then do it again.
The switch goes from zero to one over an interval of length three. Each derivative of an
average takes a difference of endpoint values. Thus the first two derivatives can be
bounded using just the values of the original step.

## Key results

* `contDiff_smoothSwitch` gives smoothness, including at the ends of the transition.
* `smoothSwitch_zero` and `smoothSwitch_one` give its values outside `(0, 3)`.
* `abs_smoothSwitch'_le` and `abs_smoothSwitch''_le_one` bound the slope and curvature by one.
-/

namespace PhyslibColdAtoms.Scattering

open Real
open scoped ContDiff

private lemma hasDerivAt_average {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => ∫ y in t - 1..t, f y) (f x - f (x - 1)) x := by
  let F := fun t => ∫ y in (0 : ℝ)..t, f y
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h (t : ℝ) : (∫ y in t - 1..t, f y) = F t - F (t - 1) :=
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  simp_rw [h]
  simpa only [Function.comp_def, mul_one] using!
    (hF x).sub ((hF (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1))

private lemma contDiff_average {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => ∫ y in t - 1..t, f y) := by
  have hd := hasDerivAt_average hf.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [funext fun x => (hd x).deriv]
  exact hf.sub (hf.comp (contDiff_id.sub contDiff_const))

private lemma average_const {f : ℝ → ℝ} {t c : ℝ}
    (hf : ∀ y ∈ Set.Icc (t - 1) t, f y = c) : (∫ y in t - 1..t, f y) = c := by
  have he : Set.EqOn f (fun _ => c) (Set.uIcc (t - 1) t) := by
    rw [Set.uIcc_of_le (by linarith : t - 1 ≤ t)]
    exact fun y hy => hf y hy
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma average_le_one {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ y, f y ≤ 1) (x : ℝ) :
    (∫ y in x - 1..x, f y) ≤ 1 := by
  calc
    _ ≤ ∫ _ in x - 1..x, (1 : ℝ) :=
      intervalIntegral.integral_mono (by linarith) (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) h
    _ = 1 := average_const fun _ _ => rfl

/-- The first average is zero up to `0` and one from `2` on. -/
noncomputable def smoothStepMean (x : ℝ) : ℝ := ∫ y in x - 1..x, smoothTransition y

private lemma smoothStepMean_zero {x : ℝ} (hx : x ≤ 0) : smoothStepMean x = 0 :=
  average_const fun _ hy => smoothTransition.zero_of_nonpos (hy.2.trans hx)

private lemma smoothStepMean_one {x : ℝ} (hx : 2 ≤ x) : smoothStepMean x = 1 :=
  average_const fun _ hy => smoothTransition.one_of_one_le (by linarith [hy.1])

private lemma smoothStepMean_contDiff : ContDiff ℝ ∞ smoothStepMean :=
  contDiff_average smoothTransition.contDiff

private lemma smoothStepMean_nonneg (x : ℝ) : 0 ≤ smoothStepMean x :=
  intervalIntegral.integral_nonneg_of_forall (by linarith) smoothTransition.nonneg

private lemma smoothStepMean_le_one (x : ℝ) : smoothStepMean x ≤ 1 :=
  average_le_one smoothTransition.continuous smoothTransition.le_one x

/-- A smooth switch from zero to one obtained by averaging twice. -/
noncomputable def smoothSwitch (x : ℝ) : ℝ := ∫ y in x - 1..x, smoothStepMean y

/-- The first derivative of the switch. -/
noncomputable def smoothSwitch' (x : ℝ) : ℝ := smoothStepMean x - smoothStepMean (x - 1)

/-- The second derivative is a second difference of the original step. -/
noncomputable def smoothSwitch'' (x : ℝ) : ℝ :=
  (smoothTransition x - smoothTransition (x - 1)) -
    (smoothTransition (x - 1) - smoothTransition (x - 1 - 1))

/-- The two averages preserve smoothness. -/
@[fun_prop] theorem contDiff_smoothSwitch : ContDiff ℝ ∞ smoothSwitch :=
  contDiff_average smoothStepMean_contDiff

/-- The slope is the difference of two consecutive averages. -/
theorem hasDerivAt_smoothSwitch (x : ℝ) : HasDerivAt smoothSwitch (smoothSwitch' x) x :=
  hasDerivAt_average smoothStepMean_contDiff.continuous x

/-- Differentiating the slope gives a second difference. -/
theorem hasDerivAt_smoothSwitch' (x : ℝ) : HasDerivAt smoothSwitch' (smoothSwitch'' x) x := by
  have hd (t : ℝ) : HasDerivAt smoothStepMean (smoothTransition t - smoothTransition (t - 1)) t :=
    hasDerivAt_average smoothTransition.continuous t
  simpa only [smoothSwitch', smoothSwitch'', Function.comp_def, mul_one] using!
    (hd x).sub ((hd (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1))

/-- Both averages vanish to the left of the transition. -/
theorem smoothSwitch_zero {x : ℝ} (hx : x ≤ 0) : smoothSwitch x = 0 :=
  average_const fun _ hy => smoothStepMean_zero (hy.2.trans hx)

/-- Both averages are one from the right endpoint onwards. -/
theorem smoothSwitch_one {x : ℝ} (hx : 3 ≤ x) : smoothSwitch x = 1 :=
  average_const fun _ hy => smoothStepMean_one (by linarith [hy.1])

/-- Averaging preserves the lower bound of zero. -/
theorem smoothSwitch_nonneg (x : ℝ) : 0 ≤ smoothSwitch x :=
  intervalIntegral.integral_nonneg_of_forall (by linarith) smoothStepMean_nonneg

/-- Averaging preserves the upper bound of one. -/
theorem smoothSwitch_le_one (x : ℝ) : smoothSwitch x ≤ 1 :=
  average_le_one smoothStepMean_contDiff.continuous smoothStepMean_le_one x

/-- The difference of the averages lies between minus one and one. -/
theorem abs_smoothSwitch'_le (x : ℝ) : |smoothSwitch' x| ≤ 1 := by
  rw [smoothSwitch', abs_le]
  constructor <;> linarith [smoothStepMean_nonneg x, smoothStepMean_le_one x,
    smoothStepMean_nonneg (x - 1), smoothStepMean_le_one (x - 1)]

/-- Monotonicity of the original step bounds the curvature by one. -/
theorem abs_smoothSwitch''_le_one (x : ℝ) : |smoothSwitch'' x| ≤ 1 := by
  have h (t : ℝ) := smoothTransition.monotone (by linarith : t - 1 ≤ t)
  rw [smoothSwitch'', abs_le]
  constructor <;> linarith [h x, h (x - 1), smoothTransition.le_one x,
    smoothTransition.nonneg (x - 1 - 1)]

/-- The slope vanishes up to the left endpoint. -/
theorem smoothSwitch'_zero {x : ℝ} (hx : x ≤ 0) : smoothSwitch' x = 0 := by
  rw [smoothSwitch', smoothStepMean_zero hx, smoothStepMean_zero (by linarith), sub_self]

/-- The slope vanishes from the right endpoint onwards. -/
theorem smoothSwitch'_zero_of_three_le {x : ℝ} (hx : 3 ≤ x) : smoothSwitch' x = 0 := by
  rw [smoothSwitch', smoothStepMean_one (by linarith), smoothStepMean_one (by linarith), sub_self]

/-- The curvature vanishes up to the left endpoint. -/
theorem smoothSwitch''_zero {x : ℝ} (hx : x ≤ 0) : smoothSwitch'' x = 0 := by
  simp only [smoothSwitch'', smoothTransition.zero_of_nonpos hx,
    smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0),
    smoothTransition.zero_of_nonpos (by linarith : x - 1 - 1 ≤ 0), sub_self]

/-- The curvature vanishes from the right endpoint onwards. -/
theorem smoothSwitch''_zero_of_three_le {x : ℝ} (hx : 3 ≤ x) : smoothSwitch'' x = 0 := by
  simp only [smoothSwitch'', smoothTransition.one_of_one_le (by linarith : 1 ≤ x),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1 - 1), sub_self]

end PhyslibColdAtoms.Scattering
