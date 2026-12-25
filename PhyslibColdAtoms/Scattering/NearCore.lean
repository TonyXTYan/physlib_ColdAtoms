/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SpaceEnergy
import PhyslibColdAtoms.Scattering.PolarFirst

/-!
# A partial wave is small near the core if the slopes are

## Overview

For a smooth function that is zero near the core, `|r ζ(r n)|² ≤ (r - κ) ∫ s² |∂ζ/∂s|² ds` along each direction `n`, by
the integral of the slope of `s ζ`. Summed over the directions, each partial wave at the distance `r` is at most
`4π (r - κ) ∫ |∇ζ|²` in the square. This holds without a core too.

## Key results

* `sq_ray_le` : along one direction.
* `sq_partOf_test_le` : **the bound for a partial wave**.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff

/-- Along a ray, the wave times the distance is small near the core if its slope is. -/
lemma sq_ray_le {z z' : ℝ → ℂ} {κ R : ℝ} (hz : ∀ s, HasDerivAt z (z' s) s) (hz' : Continuous z') (h0 : z κ = 0) (hR : z R = 0)
    {r : ℝ} (hr : r ∈ Icc κ R) : ‖(r : ℂ) * z r‖ ^ 2 ≤ (r - κ) * ∫ s in κ..R, s ^ 2 * ‖z' s‖ ^ 2 := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
  have hκR : κ ≤ R := hr.1.trans hr.2
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * z s) (z s + s * z' s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    exact (h1.mul (hz s)).congr_deriv (by ring)
  have hgc : Continuous fun s : ℝ => z s + s * z' s := hzc.add (Complex.continuous_ofReal.mul hz')
  have e1 : ∫ s in κ..R, ‖z s + s * z' s‖ ^ 2 = ∫ s in κ..R, s ^ 2 * ‖z' s‖ ^ 2 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun s => s * ‖z s‖ ^ 2) (‖z s‖ ^ 2 + s * (2 * ⟪z s, z' s⟫_ℝ)) s := fun s =>
      ((hasDerivAt_id' s).mul (hz s).norm_sq).congr_deriv (by ring)
    have hdc : Continuous fun s : ℝ => ‖z s‖ ^ 2 + s * (2 * ⟪z s, z' s⟫_ℝ) :=
      (hzc.norm.pow 2).add (continuous_id.mul (continuous_const.mul (hzc.inner hz')))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hdc.intervalIntegrable κ R)
    rw [h0, hR] at h1
    have h2 : ∀ s : ℝ, ‖z s + s * z' s‖ ^ 2 = (‖z s‖ ^ 2 + s * (2 * ⟪z s, z' s⟫_ℝ)) + s ^ 2 * ‖z' s‖ ^ 2 := fun s => by
      rw [← Complex.real_smul, @norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    simp only [h2]
    have hsc : Continuous fun s : ℝ => s ^ 2 * ‖z' s‖ ^ 2 := (continuous_pow 2).mul (hz'.norm.pow 2)
    rw [intervalIntegral.integral_add (hdc.intervalIntegrable κ R) (hsc.intervalIntegrable κ R), h1]
    simp
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s) (hgc.intervalIntegrable κ r)
  rw [h0, mul_zero, sub_zero, intervalIntegral.integral_of_le hr.1] at h3
  rw [← h3, ← e1]
  have h4 := sq_norm_integral_le (μ := volume.restrict (Ioc κ r)) (f := fun s : ℝ => z s + s * z' s)
    (hgc.integrableOn_Ioc) ((hgc.norm.pow 2).integrableOn_Ioc)
  refine h4.trans ?_
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hr.1),
    intervalIntegral.integral_of_le hκR]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (hgc.norm.pow 2).integrableOn_Ioc (ae_of_all _ fun s => sq_nonneg _) ?_)
    (sub_nonneg.2 hr.1)
  exact ae_of_all _ (Ioc_subset_Ioc_right hr.2)

/-- The slope along a direction is at most the whole slope. -/
lemma sq_along_le (A : Space3 →L[ℝ] ℂ) (n : Direction) : ‖A n‖ ^ 2 ≤ ∑ i, ‖A (axis i)‖ ^ 2 := by
  have h1 : A n = ∑ i, ((n : Space3) i : ℝ) • A (axis i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (n : Space3)]
    simp [map_sum, map_smul]
  have h2 : ‖A n‖ ≤ ∑ i, |(n : Space3) i| * ‖A (axis i)‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |(n : Space3) i|) fun i => ‖A (axis i)‖
  have h4 : ∑ i, |(n : Space3) i| ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (n : Space3)
    rw [norm_direction] at this
    simpa using this.symm
  rw [h4, one_mul] at h3
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3

/-- **A partial wave of a test function is small near the core**, by the mean square of the slopes. -/
theorem sq_partOf_test_le {κ : ℝ} (hκ : 0 ≤ κ) (ζ : testFunctions κ) (l : ℕ) (m : Direction) {r : ℝ} (hr : κ < r) :
    ‖partOf l m ζ r‖ ^ 2 ≤ 4 * Real.pi * ((r - κ) * slopeSq ζ) := by
  have hr0 : 0 < r := hκ.trans_lt hr
  obtain ⟨F, hF⟩ : ∃ F : Space3 → ℝ, F = fun x => ∑ i, ‖fderiv ℝ (ζ : Space3 → ℂ) x (axis i)‖ ^ 2 := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]; exact continuous_finsetSum _ fun i _ => (contDiff_along ζ.2.1 _).continuous.norm.pow 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [hF]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  -- beyond some radius there is nothing
  obtain ⟨R, hR⟩ : ∃ R, ∀ x : Space3, R ≤ ‖x‖ → x ∉ tsupport (ζ : Space3 → ℂ) := by
    obtain ⟨R, hR⟩ := ζ.2.2.1.isBounded.exists_norm_le
    exact ⟨R + 1, fun x hx h => by have := hR x h; linarith⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = max (max R r) (κ + 1) := ⟨_, rfl⟩
  have hRR : R ≤ R' := hR' ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hrR : r ≤ R' := hR' ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκR : κ ≤ R' := hr.le.trans hrR
  have hR0 : 0 < R' := hr0.trans_le hrR
  have hn : ∀ (n : Direction) {s : ℝ}, 0 ≤ s → ‖s • (n : Space3)‖ = s := fun n s hs => by
    rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hs]
  have hFz : ∀ x, R' ≤ ‖x‖ → F x = 0 := fun x hx => by
    rw [hF]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : fderiv ℝ (ζ : Space3 → ℂ) x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hR x (hRR.trans hx) (tsupport_fderiv_subset ℝ h)
    rw [h1]; simp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) R').exists_bound_of_continuousOn hFc.continuousOn
  have hray : ∀ n : Direction, Continuous fun s : ℝ => s ^ 2 * F (s • (n : Space3)) := fun n =>
    (continuous_pow 2).mul (hFc.comp (by fun_prop))
  have hzero : ∀ (n : Direction) (s : ℝ), s ∈ Ioi (0 : ℝ) \ Ioc 0 R' → s ^ 2 * F (s • (n : Space3)) = 0 := fun n s hs => by
    have h1 : R' < s := by by_contra h; exact hs.2 ⟨hs.1, not_lt.1 h⟩
    rw [hFz _ (by rw [hn n (le_of_lt hs.1)]; exact h1.le), mul_zero]
  have hioc : ∀ n : Direction, IntegrableOn (fun s : ℝ => s ^ 2 * F (s • (n : Space3))) (Ioi 0) := fun n =>
    ((hray n).integrableOn_Ioc (a := 0) (b := R')).of_forall_sdiff_eq_zero measurableSet_Ioi (hzero n)
  have hval : ∀ n : Direction, ∫ s in Ioi (0 : ℝ), s ^ 2 * F (s • (n : Space3)) = ∫ s in (0 : ℝ)..R', s ^ 2 * F (s • (n : Space3)) :=
    fun n => by
      rw [intervalIntegral.integral_of_le hR0.le]
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun s hs => hs.1) (hzero n))
  obtain ⟨i1, i2, i3⟩ := integral_rays hF0 hFc.aestronglyMeasurable hioc (B := R' ^ 2 * C * R') fun n => by
    rw [hval]
    refine (intervalIntegral.integral_mono_on hR0.le ((hray n).intervalIntegrable _ _) (by simp) fun s hs => ?_).trans
      (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]) : ∫ _s in (0 : ℝ)..R', R' ^ 2 * C ≤ _)
    refine mul_le_mul (pow_le_pow_left₀ hs.1 hs.2 2) ((le_abs_self _).trans (hC _ ?_)) (hF0 _) (sq_nonneg _)
    rw [mem_closedBall_zero_iff, hn n hs.1]; exact hs.2
  have hsl : ∫ x, F x = slopeSq ζ := by
    rw [hF, slopeSq]
    refine integral_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun x => ‖fderiv ℝ (ζ : Space3 → ℂ) x (axis i)‖ ^ 2 := (contDiff_along ζ.2.1 _).continuous.norm.pow 2
    exact h1.integrable_of_hasCompactSupport (HasCompactSupport.intro (compact_along ζ.2.2.1 (axis i)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; simp)
  refine (sq_norm_partOf_le hκ ζ.2.1.continuous.continuousOn l m hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← integral_const_mul, ← hsl, i3, ← integral_const_mul]
  -- one direction at a time
  have hI : Integrable (fun n : Direction => ∫ s in Ioi (0 : ℝ), s ^ 2 * F (s • (n : Space3))) solidAngle := by
    refine Integrable.of_bound i2 (R' ^ 2 * C * R') (ae_of_all _ fun n => ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (sq_nonneg _) (hF0 _)), hval]
    refine (intervalIntegral.integral_mono_on hR0.le ((hray n).intervalIntegrable _ _) (by simp) fun s hs => ?_).trans
      (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]) : ∫ _s in (0 : ℝ)..R', R' ^ 2 * C ≤ _)
    refine mul_le_mul (pow_le_pow_left₀ hs.1 hs.2 2) ((le_abs_self _).trans (hC _ ?_)) (hF0 _) (sq_nonneg _)
    rw [mem_closedBall_zero_iff, hn n hs.1]; exact hs.2
  refine integral_mono (integrable_direction (g := fun n : Direction => r ^ 2 * ‖(ζ : Space3 → ℂ) (r • (n : Space3))‖ ^ 2)
    (continuous_const.mul ((ζ.2.1.continuous.comp (by fun_prop)).norm.pow 2))) (hI.const_mul _) fun n => ?_
  have hz : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (ζ : Space3 → ℂ) (s • (n : Space3))) (fderiv ℝ (ζ : Space3 → ℂ) (s • (n : Space3)) n) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => s • (n : Space3)) (n : Space3) s := by simpa using (hasDerivAt_id s).smul_const (n : Space3)
    exact ((ζ.2.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
  have hz' : Continuous fun s : ℝ => fderiv ℝ (ζ : Space3 → ℂ) (s • (n : Space3)) n :=
    (contDiff_along ζ.2.1 (n : Space3)).continuous.comp (by fun_prop)
  have h1 := sq_ray_le hz hz' (κ := κ) (R := R') (testFunctions_zero ζ (by rw [mem_ofPred_eq, hn n hκ]; exact lt_irrefl κ))
    (image_eq_zero_of_notMem_tsupport (hR _ (by rw [hn n hR0.le]; exact hRR))) ⟨hr.le, hrR⟩
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hr.le))
  rw [hval]
  refine (intervalIntegral.integral_mono_on hκR (((continuous_pow 2).mul (hz'.norm.pow 2)).intervalIntegrable _ _)
    ((hray n).intervalIntegrable _ _) fun s _ => ?_).trans ?_
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [hF]; exact sq_along_le _ n
  · rw [intervalIntegral.integral_of_le hκR, intervalIntegral.integral_of_le hR0.le]
    refine setIntegral_mono_set (hray n).integrableOn_Ioc (ae_of_all _ fun s => mul_nonneg (sq_nonneg _) (hF0 _)) ?_
    exact ae_of_all _ (Ioc_subset_Ioc_left hκ)

end PhyslibColdAtoms.Scattering
