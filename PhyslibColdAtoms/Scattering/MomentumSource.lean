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

* `uniformBox_variance` allows any positive shear bound up to 10⁻⁵.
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

/-- A centred sheared box of half total momenta with shear bound b. -/
def momentumBox (b : ℝ) : Set Space3 := kickCell (-(1 / 4)) b (1 / 10 ^ 5)

/-- Half total momenta in the box satisfy three independent bounds
in the sheared frame. -/
theorem mem_momentumBox {s : Space3} {b : ℝ} :
    s ∈ momentumBox b ↔ |s 0 - s 1| ≤ b ∧ |s 1| ≤ 1 / 10 ^ 5 ∧ |s 2| ≤ 1 / 10 ^ 5 := by
  rw [momentumBox, mem_kickCell, sub_neg_eq_add, sub_add_cancel]

/-- The volume of the box scales linearly with its shear bound. -/
theorem momentumBox_volume {b : ℝ} (hb : 0 ≤ b) :
    volume.real (momentumBox b) = 8 * b / 10 ^ 10 := by
  rw [momentumBox, kickCell_volume _ hb (by norm_num)]
  ring

private lemma measurable_box (b : ℝ) : MeasurableSet (momentumBox b) :=
  measurableSet_kickCell _ _ _

private lemma box_volume {b : ℝ} (hb : 0 < b) :
    0 < volume (momentumBox b) ∧ volume (momentumBox b) < ⊤ := by
  apply ENNReal.toReal_pos_iff.mp
  rw [← Measure.real, momentumBox_volume hb.le]
  positivity

private lemma ball_subset_box {b : ℝ} (hu : b ≤ 1 / 10 ^ 5) :
    Metric.ball (0 : Space3) (b / 2) ⊆ momentumBox b := by
  intro s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hi (i : Fin 3) : |s i| < b / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le s i : |s i| ≤ ‖s‖).trans_lt hs
  exact mem_momentumBox.mpr ⟨by linarith only [abs_sub (s 0) (s 1), hi 0, hi 1],
    by linarith only [hi 1, hu], by linarith only [hi 2, hu]⟩

private lemma box_norm {b : ℝ} (hu : b ≤ 1 / 10 ^ 5)
    {s : Space3} (hs : s ∈ momentumBox b) : ‖s‖ < 1 := by
  obtain ⟨hx, hy, hz⟩ := mem_momentumBox.mp hs
  have ha := abs_le.mp hx
  have hb := abs_le.mp hy
  have h₀ : |s 0| ≤ 0.1 := by rw [abs_le]; constructor <;> linarith
  have sq {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linarith only [sq h₀, sq hy, sq hz]

/-- Uniform law on the sheared box of half total momenta for b positive. -/
def uniformBox (b : ℝ) : Measure Space3 :=
  (volume (momentumBox b))⁻¹ • volume.restrict (momentumBox b)

/-- Positive shear gives a nonzero, finite normalising constant. -/
theorem uniformBox_probability {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (uniformBox b) where
  measure_univ := by
    rw [uniformBox, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (box_volume hb).1.ne' (box_volume hb).2.ne]

/-- The uniform law is supported on the stated box. -/
theorem uniformBox_mem (b : ℝ) : ∀ᵐ s ∂uniformBox b, s ∈ momentumBox b := by
  have h := ae_restrict_mem (μ := volume) (measurable_box b)
  rw [ae_iff] at h ⊢
  rw [uniformBox, smul_apply, h, smul_zero]

/-- The probability of a narrower centred box is exactly the ratio
of the shear bounds. The two transverse tolerances stay fixed. -/
theorem uniformBox_inner {b c : ℝ} (hc : 0 ≤ c) (h : c ≤ b) :
    (uniformBox b).real (momentumBox c) = c / b := by
  have hi : momentumBox c ⊆ momentumBox b := by
    intro s hs
    obtain ⟨ha, hu⟩ := mem_momentumBox.mp hs
    exact mem_momentumBox.mpr ⟨ha.trans h, hu⟩
  rw [Measure.real, uniformBox, smul_apply, Measure.restrict_apply (measurable_box c),
    inter_eq_left.mpr hi, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, momentumBox_volume (hc.trans h), momentumBox_volume hc]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- A projection of the actual total momentum P = 2s along a fixed vector. -/
def totalComponent (v s : Space3) : ℝ := ⟪v, (2 : ℝ) • s⟫

private lemma component_continuous (v : Space3) : Continuous (totalComponent v) := by
  unfold totalComponent
  fun_prop

private lemma component_bound {b : ℝ} (hu : b ≤ 1 / 10 ^ 5)
    (v : Space3) {s : Space3} (h : s ∈ momentumBox b) :
    |totalComponent v s| ≤ 2 * ‖v‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [box_norm hu h, norm_nonneg v]

/-- Reflection symmetry gives zero mean total momentum in every direction. -/
theorem uniformBox_mean (b : ℝ) (v : Space3) :
    (∫ s, totalComponent v s ∂uniformBox b) = 0 := by
  classical
  let f := (momentumBox b).indicator (totalComponent v)
  have hodd : (fun s => f (-s)) = fun s => -f s := by
    ext s
    have hmem : -s ∈ momentumBox b ↔ s ∈ momentumBox b := by
      simp only [mem_momentumBox, PiLp.neg_apply, neg_sub_neg, abs_sub_comm (s 1) (s 0), abs_neg]
    by_cases h : s ∈ momentumBox b <;>
      simp [f, hmem, h, totalComponent, inner_neg_right]
  have he := integral_neg_eq_self f volume
  rw [hodd, integral_neg] at he
  rw [uniformBox, integral_smul_measure, ← integral_indicator (measurable_box b)]
  have hz : (∫ s, f s) = 0 := by linarith only [he]
  rw [hz, smul_zero]

/-- For every positive shear bound up to 10⁻⁵ each nonzero linear
projection of the actual total momentum has positive variance. -/
theorem uniformBox_variance {b : ℝ} (hb : 0 < b) (hu : b ≤ 1 / 10 ^ 5)
    {v : Space3} (hv : v ≠ 0) : 0 < variance (totalComponent v) (uniformBox b) := by
  let _ := uniformBox_probability hb
  have hc := component_continuous v
  have hi : Integrable (fun s => totalComponent v s ^ 2) (uniformBox b) := by
    refine (integrable_const ((2 * ‖v‖) ^ 2)).mono'
      (hc.pow 2).aestronglyMeasurable ?_
    filter_upwards [uniformBox_mem b] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (component_bound hu v hs) 2
  rw [variance_eq_integral hc.aemeasurable, uniformBox_mean]
  simp only [sub_zero]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mpr
  let t : ℝ := (b / 4) / ‖v‖
  have hp := norm_pos_iff.mpr hv
  have ht : 0 < t := by unfold t; positivity
  let U := Metric.ball (0 : Space3) (b / 2) ∩ {s | totalComponent v s ≠ 0}
  have ho : IsOpen U := Metric.isOpen_ball.inter (isOpen_ne_fun hc continuous_const)
  have hn : U.Nonempty := by
    refine ⟨t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      unfold t
      rw [div_mul_cancel₀ _ hp.ne']
      linarith
    · change totalComponent v (t • v) ≠ 0
      rw [totalComponent, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      positivity
  have hs : U ⊆ Function.support fun s => totalComponent v s ^ 2 :=
    fun _ h => pow_ne_zero _ h.2
  have hs' : U ⊆ momentumBox b := fun _ h => ball_subset_box hu h.1
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [uniformBox, smul_apply, Measure.restrict_apply ho.measurableSet,
    inter_eq_left.mpr hs', smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (box_volume hb).2.ne)
    (ho.measure_pos volume hn).ne'

/-- The box for s = P/2 permits |P₀−P₁| ≤ 4 × 10⁻¹⁴ and
|P₁|, |P₂| ≤ 2 × 10⁻⁵. -/
def boostBox : Set Space3 := {s | SmallBoost s}

/-- The original source uses the fixed shear allowance for the 901 strips. -/
lemma boostBox_eq : boostBox = momentumBox (2 / 10 ^ 14) := by
  ext s
  rw [mem_momentumBox]
  exact ⟨fun hs => ⟨hs.shear, hs.second, hs.third⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Uniform half total momentum throughout the sheared three-dimensional box. -/
def boxSource : Measure Space3 := (volume boostBox)⁻¹ • volume.restrict boostBox

private lemma boxSource_eq : boxSource = uniformBox (2 / 10 ^ 14) := by
  rw [boxSource, boostBox_eq, uniformBox]

/-- Restriction to the box and division by its positive, finite volume give unit mass. -/
instance : IsProbabilityMeasure boxSource := by
  rw [boxSource_eq]
  exact uniformBox_probability (by norm_num)

/-- Every sector outside the prescribed tolerances has probability zero. -/
theorem boxSource_small : ∀ᵐ s ∂boxSource, SmallBoost s := by
  change ∀ᵐ s ∂boxSource, s ∈ boostBox
  rw [boxSource_eq, boostBox_eq]
  exact uniformBox_mem _

/-- The total momentum has mean zero in every direction. -/
theorem boxSource_mean (v : Space3) : (∫ s, totalComponent v s ∂boxSource) = 0 := by
  rw [boxSource_eq]
  exact uniformBox_mean _ _

/-- This is a genuine three-dimensional spread. No nonzero direction,
including that of the kick, has a deterministic total momentum. -/
theorem boxSource_variance {v : Space3} (hv : v ≠ 0) :
    0 < variance (totalComponent v) boxSource := by
  rw [boxSource_eq]
  exact uniformBox_variance (by norm_num) (by norm_num) hv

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
