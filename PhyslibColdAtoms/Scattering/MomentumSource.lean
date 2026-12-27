/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.MixedBell

/-!
# An explicit three-dimensional source for the Bragg test

## Overview

Take the uniform law on the entire allowed box of half total momenta.
It is symmetric about zero, and every nonzero linear projection of the
total momentum has strictly positive variance. The kick direction has a
particularly narrow tolerance because free phases vary rapidly at long
flight times.

## Key results

* `boxSource_small` gives the required support property almost surely.
* `boxSource_mean` and `boxSource_variance` describe the actual total
  momentum, twice the random half momentum.
* `boxSource_bell` instantiates the all-pair theorem for this continuous
  source and a concrete common shell and calibrated pulse family.

## Hypotheses

Classical mixing over the centre-of-mass motion, independent of the
settings, with the same relative shell in all sectors. The arms are
distinguishable, the masses and sphere radius are one and ℏ = 1.
There is no lower bound on a laboratory production rate.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

/-- The box for s = P/2 permits |P₀−P₁| ≤ 4 × 10⁻¹⁴ and
|P₁|, |P₂| ≤ 2 × 10⁻⁵. -/
def boostBox : Set Space3 := {s | SmallBoost s}

private lemma measurable_box : MeasurableSet boostBox := by
  have h : boostBox = {s : Space3 | |s 0 - s 1| ≤ 2 / 10 ^ 14} ∩
      ({s : Space3 | |s 1| ≤ 1 / 10 ^ 5} ∩ {s : Space3 | |s 2| ≤ 1 / 10 ^ 5}) := by
    ext s
    exact ⟨fun hs => ⟨hs.shear, hs.second, hs.third⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [h]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))

private lemma ball_subset_box : Metric.ball (0 : Space3) (1 / 10 ^ 14) ⊆ boostBox := by
  intro s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hu (i : Fin 3) : |s i| < 1 / 10 ^ 14 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le s i : |s i| ≤ ‖s‖).trans_lt hs
  exact ⟨by linarith only [abs_sub (s 0) (s 1), hu 0, hu 1],
    by linarith only [hu 1], by linarith only [hu 2]⟩

private lemma box_norm {s : Space3} (hs : SmallBoost s) : ‖s‖ < 1 := by
  have ha := abs_le.mp hs.shear
  have hb := abs_le.mp hs.second
  have hu : |s 0| ≤ 0.1 := by rw [abs_le]; constructor <;> linarith
  have sq {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linarith only [sq hu, sq hs.second, sq hs.third]

private lemma box_finite : volume boostBox ≠ ⊤ := by
  have hs : boostBox ⊆ Metric.ball (0 : Space3) 1 :=
    fun _ h => Metric.mem_ball.mpr (by rw [dist_zero_right]; exact box_norm h)
  exact ((measure_mono hs).trans_lt measure_ball_lt_top).ne

private lemma box_pos : 0 < volume boostBox :=
  (Metric.isOpen_ball.measure_pos volume
    ⟨0, Metric.mem_ball.mpr (by simp)⟩).trans_le (measure_mono ball_subset_box)

/-- Uniform half total momentum throughout the sheared three-dimensional box. -/
def boxSource : Measure Space3 := (volume boostBox)⁻¹ • volume.restrict boostBox

/-- Restriction to the box and division by its positive, finite volume give unit mass. -/
instance : IsProbabilityMeasure boxSource where
  measure_univ := by
    rw [boxSource, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel box_pos.ne' box_finite]

/-- Every sector outside the prescribed tolerances has probability zero. -/
theorem boxSource_small : ∀ᵐ s ∂boxSource, SmallBoost s := by
  have h := ae_restrict_mem (μ := volume) measurable_box
  change ∀ᵐ s ∂boxSource, s ∈ boostBox
  rw [ae_iff] at h ⊢
  rw [boxSource, smul_apply, h, smul_zero]

/-- A projection of the actual total momentum P = 2s along a fixed vector. -/
def totalComponent (v s : Space3) : ℝ := ⟪v, (2 : ℝ) • s⟫

private lemma component_continuous (v : Space3) : Continuous (totalComponent v) := by
  unfold totalComponent
  fun_prop

private lemma component_bound (v : Space3) {s : Space3} (h : SmallBoost s) :
    |totalComponent v s| ≤ 2 * ‖v‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [box_norm h, norm_nonneg v]

/-- The total momentum has mean zero in every direction. -/
theorem boxSource_mean (v : Space3) : (∫ s, totalComponent v s ∂boxSource) = 0 := by
  classical
  let f := boostBox.indicator (totalComponent v)
  have hodd : (fun s => f (-s)) = fun s => -f s := by
    ext s
    have hmem : -s ∈ boostBox ↔ s ∈ boostBox :=
      ⟨fun h => by simpa [boostBox] using SmallBoost.neg h, fun h => SmallBoost.neg h⟩
    by_cases h : s ∈ boostBox <;>
      simp [f, hmem, h, totalComponent, inner_neg_right]
  have he := integral_neg_eq_self f volume
  rw [hodd, integral_neg] at he
  rw [boxSource, integral_smul_measure, ← integral_indicator measurable_box]
  have hz : (∫ s, f s) = 0 := by linarith only [he]
  rw [hz, smul_zero]

/-- This is a genuine three-dimensional spread. No nonzero direction,
including that of the kick, has a deterministic total momentum. -/
theorem boxSource_variance {v : Space3} (hv : v ≠ 0) :
    0 < variance (totalComponent v) boxSource := by
  have hc := component_continuous v
  have hi : Integrable (fun s => totalComponent v s ^ 2) boxSource := by
    refine (integrable_const ((2 * ‖v‖) ^ 2)).mono'
      (hc.pow 2).aestronglyMeasurable ?_
    filter_upwards [boxSource_small] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (component_bound v hs) 2
  rw [variance_eq_integral hc.aemeasurable, boxSource_mean]
  simp only [sub_zero]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mpr
  let t : ℝ := (1 / 10 ^ 15) / ‖v‖
  have hp := norm_pos_iff.mpr hv
  have ht : 0 < t := by unfold t; positivity
  let U := Metric.ball (0 : Space3) (1 / 10 ^ 14) ∩ {s | totalComponent v s ≠ 0}
  have ho : IsOpen U := Metric.isOpen_ball.inter (isOpen_ne_fun hc continuous_const)
  have hn : U.Nonempty := by
    refine ⟨t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      unfold t
      rw [div_mul_cancel₀ _ hp.ne']
      norm_num
    · change totalComponent v (t • v) ≠ 0
      rw [totalComponent, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      positivity
  have hu : U ⊆ Function.support fun s => totalComponent v s ^ 2 :=
    fun _ h => pow_ne_zero _ h.2
  have hu' : U ⊆ boostBox := fun _ h => ball_subset_box h.1
  refine lt_of_lt_of_le ?_ (measure_mono hu)
  rw [boxSource, smul_apply, Measure.restrict_apply ho.measurableSet,
    inter_eq_left.mpr hu', smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr box_finite) (ho.measure_pos volume hn).ne'

open KickSelection

/-- The exact relative shell, nominal pulses and the continuous box
law satisfy the all-pair guarantee at time 10⁹. -/
theorem boxSource_bell :
    2 + 85 / 10 ^ 13 <
      strips.mixedCHSH (sphereMeasurement 1000000000 shellInput) boxSource
        (.nominal _) (.nominal _) (.nominal _) (.nominal _) :=
  movingStrips boxSource boxSource_small _ _ _ _ (by norm_num)

end

end PhyslibColdAtoms.Scattering
