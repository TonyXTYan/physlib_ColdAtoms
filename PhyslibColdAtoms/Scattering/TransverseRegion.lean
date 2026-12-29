/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EvenPacket
import PhyslibColdAtoms.Scattering.HardSphereBell

/-!
# A transverse momentum selection for the shell beam

## Overview

A ball of radius `1/32` about the point `(1/4, 0, 0)` lies near the peak of
the incident shell. Reflection in the plane `x = y` maps it to a disjoint
ball of the same volume. The incident amplitude is invariant under reflection.

## Key results

* `transverseRegion_disjoint` separates the two selections in momentum space.
* `shellBeam_transverse_weight_strong` bounds the weight of the first ball
  below by `1/12500`.

## Hypotheses

The weight uses the explicit radial amplitude `shellBeam` and three-dimensional
Lebesgue measure, before normalisation.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

/-- A small ball on the transverse axis at the peak of the incident beam. -/
noncomputable def transverseRegion : Set Space3 :=
  Metric.ball ((1 / 4 : ℝ) • (haloAxis 0 : Space3)) (1 / 32)

/-- The selected ball is measurable. -/
lemma measurableSet_transverseRegion : MeasurableSet transverseRegion := measurableSet_ball

/-- The selected ball has finite volume. -/
lemma volume_transverseRegion_lt_top : volume transverseRegion < ⊤ := measure_ball_lt_top

/-- Swapping the transverse axes takes the selection to the corresponding ball
about the second axis. -/
theorem transverseRegion_image :
    swapTransverse '' transverseRegion =
      Metric.ball ((1 / 4 : ℝ) • (haloAxis 1 : Space3)) (1 / 32) := by
  have hx : swapTransverse (haloAxis 0) = (haloAxis 1 : Space3) :=
    Submodule.reflection_sub (by simp)
  have hc : swapTransverse ((1 / 4 : ℝ) • (haloAxis 0 : Space3)) =
      (1 / 4 : ℝ) • (haloAxis 1 : Space3) := by rw [map_smul, hx]
  rw [← hc]
  exact swapTransverse.toIsometryEquiv.image_ball _ _

/-- The ball and its reflected image are disjoint. -/
theorem transverseRegion_disjoint :
    Disjoint transverseRegion (swapTransverse '' transverseRegion) := by
  rw [transverseRegion_image, transverseRegion]
  apply Metric.ball_disjoint_ball
  have hxy : inner ℝ (haloAxis 0 : Space3) (haloAxis 1 : Space3) = 0 := by
    change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0) _ = _
    rw [EuclideanSpace.basisFun_inner]
    norm_num [haloAxis, PiLp.single_apply]
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sub_sq_real, hxy]
  norm_num

/-- The radial amplitude is unchanged by the transverse reflection. -/
theorem shellBeam_transverse (K : Space3) : shellBeam (swapTransverse K) = shellBeam K := by
  rw [shellBeam, shellBeam, swapTransverse.norm_map]

/-- On the selected ball the amplitude is at least `(15/16)³`. -/
theorem shellBeam_transverse_weight_strong :
    (1 / 12500 : ℝ) ≤ ∫ K in transverseRegion, ‖shellBeam K‖ ^ 2 := by
  have hbound (K : Space3) (hK : K ∈ transverseRegion) :
      ((15 / 16 : ℝ) ^ 3) ^ 2 ≤ ‖shellBeam K‖ ^ 2 := by
    have hd := (abs_norm_sub_norm_le K ((1 / 4 : ℝ) • (haloAxis 0 : Space3))).trans
      (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hK).le :
        ‖K - (1 / 4 : ℝ) • (haloAxis 0 : Space3)‖ ≤ 1 / 32)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show ‖(haloAxis 0 : Space3)‖ = 1 by simp, mul_one, abs_le] at hd
    have hp : (15 / 16 : ℝ) ≤ max 0 (1 - (8 * ‖K‖ - 2) ^ 2) := by
      apply le_max_of_le_right
      nlinarith [hd.1, hd.2]
    change _ ≤ ‖((max 0 (1 - (8 * ‖K‖ - 2) ^ 2) ^ 3 : ℝ) : ℂ)‖ ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const volume_transverseRegion_lt_top.ne)
    shellBeam_isPacket.integrable_norm_sq.integrableOn measurableSet_transverseRegion hbound)
  rw [setIntegral_const, smul_eq_mul, Measure.real, transverseRegion,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  norm_num
  linarith [Real.pi_gt_three]

end PhyslibColdAtoms.Scattering
