/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.SourceField

/-!
# The condensate state is bounded and goes to zero far away

## Overview

A weak solution `φ ≥ 0` of `-Δφ + wφ + 2cφ³ = νφ` is tested against the wave of a point source at `x`. The trap
and the repulsion only lower the result, and so `φ(x)` is bounded by the number of atoms within a distance 2 of `x`.

## Key results

* `weak_at_source` : the equation, tested against the wave of a point source.
* `exists_le_nearby` : **`φ(x) ≤ K (∫φ² near x)^{1/2}`** at almost every point.
* `tendsto_nearby` : the number of atoms near `x` goes to zero far away.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, section 8.6.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal

lemma sqDist_neg (x : Pos 3) : sqDist (-x) = sqDist x := by simp [sqDist]

lemma source_sub_comm (ε : ℝ) (x t : Pos 3) : source ε (t - x) = source ε (x - t) := by
  rw [source, source, ← neg_sub x t, sqDist_neg]

lemma rest_sub_comm (x t : Pos 3) : rest (t - x) = rest (x - t) := by
  rw [rest, rest, ← neg_sub x t, sqDist_neg]

lemma IsTest.shift {η : Pos 3 → ℝ} (h : IsTest η) (x : Pos 3) : IsTest fun t => η (t - x) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  support := h.support.comp_homeomorph (Homeomorph.subRight x)

/-- The equation, with the derivatives on a test function. -/
def IsWeakState (w : Pos 3 → ℝ) (c ν : ℝ) (φ : Pos 3 → ℝ) : Prop :=
  ∀ η, IsTest η → -(∫ x, φ x * lapR η x) + (∫ x, φ x * (w x * η x)) + 2 * (c * ∫ x, φ x ^ 3 * η x) =
    ν * ∫ x, φ x * η x

/-- **The equation, tested against the wave of a point source.** -/
lemma weak_at_source {w : Pos 3 → ℝ} {c ν : ℝ} {φ : Pos 3 → ℝ} (h : IsWeakState w c ν φ) (hφ : MemLp φ 2 volume)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (x : Pos 3) :
    ∫ t, φ t * smallBall ε (t - x) = ν * (∫ t, φ t * source ε (t - x)) - (∫ t, φ t * (w t * source ε (t - x))) -
      2 * (c * ∫ t, φ t ^ 3 * source ε (t - x)) - ∫ t, φ t * rest (t - x) := by
  have h2 := h _ ((isTest_source hε).shift x)
  have cb : Continuous fun t => smallBall ε (t - x) := (continuous_smallBall hε).comp (continuous_id.sub continuous_const)
  have mb : MemLp (fun t => smallBall ε (t - x)) 2 volume :=
    cb.memLp_of_hasCompactSupport ((compactSupport_smallBall hε).comp_homeomorph (Homeomorph.subRight x))
  have i1 : Integrable fun t => φ t * smallBall ε (t - x) := hφ.integrable_mul mb
  have i2 : Integrable fun t => φ t * rest (t - x) := hφ.integrable_mul (isTest_rest.shift x).memLp
  have e : ∫ t, φ t * lapR (fun t => source ε (t - x)) t =
      -((∫ t, φ t * smallBall ε (t - x)) + ∫ t, φ t * rest (t - x)) := by
    rw [← integral_add i1 i2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [lapR_source hε h1]
    ring
  rw [e] at h2
  linarith

/-- The number of atoms within a distance 2 of `x`. -/
noncomputable def nearby (φ : Pos 3 → ℝ) (x : Pos 3) : ℝ := ∫ t in Metric.closedBall x 2, φ t ^ 2

/-- Cauchy and Schwarz near `x`. -/
lemma abs_integral_le_nearby {φ η : Pos 3 → ℝ} (hφ : MemLp φ 2 volume) (hη : MemLp η 2 volume) {x : Pos 3}
    (h0 : ∀ t, 2 < ‖t - x‖ → η t = 0) : |∫ t, φ t * η t| ≤ √(nearby φ x) * √(∫ t, η t ^ 2) := by
  have hB : MeasurableSet (Metric.closedBall x (2 : ℝ)) := Metric.isClosed_closedBall.measurableSet
  have h1 := abs_integral_mul_le (hφ.indicator hB.nullMeasurableSet) hη
  have e1 : ∫ t, (Metric.closedBall x (2 : ℝ)).indicator φ t * η t = ∫ t, φ t * η t := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    by_cases ht : t ∈ Metric.closedBall x (2 : ℝ)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, h0 t (by rwa [mem_closedBall_iff_norm, not_le] at ht), mul_zero, mul_zero]
  have e2 : ∫ t, (Metric.closedBall x (2 : ℝ)).indicator φ t ^ 2 = nearby φ x := by
    rw [nearby, ← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    by_cases ht : t ∈ Metric.closedBall x (2 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_pow two_ne_zero]
  rwa [e1, e2] at h1

lemma two_lt_sqDist {x : Pos 3} (hx : 2 < ‖x‖) : 2 < sqDist x := by nlinarith [norm_sq_le_sqDist x]

lemma source_far (ε : ℝ) {x : Pos 3} (hx : 2 < ‖x‖) : source ε x = 0 := by
  rw [source, cutAt_zero (two_lt_sqDist hx).le, zero_mul, mul_zero]

lemma rest_far {x : Pos 3} (hx : 2 < ‖x‖) : rest x = 0 := by
  obtain ⟨d1, d2⟩ := deriv_cutAt_eq_zero (Or.inr (two_lt_sqDist hx))
  rw [rest, restAt, d1, d2]; ring

lemma exists_integral_source_sq_le : ∃ C, ∀ ε > 0, ∀ x, ∫ t, source ε (t - x) ^ 2 ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_source_le
  refine ⟨C * ∫ x, invSq x, fun ε hε x => ?_⟩
  rw [integral_sub_right_eq_self (fun t => source ε t ^ 2), ← integral_const_mul]
  refine integral_mono_ae ((isTest_source hε).integrable_pow two_ne_zero) (integrable_invSq.const_mul C) ?_
  filter_upwards [ae_ne_zero] with t ht using (hC ε hε t ht).1

/-- **At almost every point, the state is bounded by the number of atoms nearby.** -/
theorem exists_le_nearby {w : Pos 3 → ℝ} (h0 : ∀ x, 0 ≤ w x) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν)
    {φ : Pos 3 → ℝ} (h : IsWeakState w c ν φ) (hφ : MemLp φ 2 volume) (hpos : ∀ᵐ x, 0 ≤ φ x) :
    ∃ K, 0 ≤ K ∧ ∀ᵐ x, φ x ≤ K * √(nearby φ x) := by
  obtain ⟨C, hC⟩ := exists_integral_source_sq_le
  refine ⟨ν * √C + √(∫ t, rest t ^ 2), by positivity, ?_⟩
  filter_upwards [tendsto_smallBall (hφ.locallyIntegrable (by norm_num))] with x hx
  refine le_of_tendsto' hx fun n => ?_
  have hε := tiny_pos n
  rw [weak_at_source h hφ hε (tiny_le_one n) x]
  have p1 : 0 ≤ ∫ t, φ t * (w t * source (tiny n) (t - x)) := integral_nonneg_of_ae (by
    filter_upwards [hpos] with t ht using mul_nonneg ht (mul_nonneg (h0 t) (source_nonneg hε _)))
  have p2 : 0 ≤ ∫ t, φ t ^ 3 * source (tiny n) (t - x) := integral_nonneg_of_ae (by
    filter_upwards [hpos] with t ht using mul_nonneg (pow_nonneg ht 3) (source_nonneg hε _))
  have p3 := mul_nonneg hc p2
  have q1 := abs_integral_le_nearby hφ ((isTest_source hε).shift x).memLp (x := x) fun t ht => source_far _ ht
  have q2 := abs_integral_le_nearby hφ (isTest_rest.shift x).memLp (x := x) fun t ht => rest_far ht
  rw [integral_sub_right_eq_self (fun t => rest t ^ 2)] at q2
  have q3 := (le_abs_self _).trans (q1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC _ hε x))
    (Real.sqrt_nonneg _)))
  have q4 := mul_le_mul_of_nonneg_left q3 hν
  have q5 := (neg_abs_le _).trans' (neg_le_neg q2)
  linarith

/-- The number of atoms near `x` is small far away. -/
lemma nearby_small {φ : Pos 3 → ℝ} (hφ : MemLp φ 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ x, R < ‖x‖ → nearby φ x ≤ δ := by
  have hi := hφ.integrable_sq
  obtain ⟨R, hR0, hR⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_cutoff hi).eventually (lt_mem_nhds (sub_lt_self (∫ x, φ x ^ 2) hδ)))).exists
  have hs := compactSupport_cutoff hR0
  obtain ⟨R', hR'⟩ := hs.isBounded.subset_closedBall 0
  refine ⟨R' + 2, fun x hx => ?_⟩
  have i1 : Integrable fun t => φ t ^ 2 * cutoff R t ^ 2 := by
    refine hi.mul_bdd (c := 1) ((contDiff_cutoff R).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (cutoff_nonneg R t) (cutoff_le_one R t)
  have hB : MeasurableSet (Metric.closedBall x (2 : ℝ)) := Metric.isClosed_closedBall.measurableSet
  have h1 : nearby φ x ≤ ∫ t, (φ t ^ 2 - φ t ^ 2 * cutoff R t ^ 2) := by
    rw [nearby, ← integral_indicator hB]
    refine integral_mono (hi.indicator hB) (hi.sub i1) fun t => ?_
    by_cases ht : t ∈ Metric.closedBall x (2 : ℝ)
    · have h2 : t ∉ tsupport (cutoff R) := fun h3 => by
        have h4 := mem_closedBall_zero_iff.1 (hR' h3)
        rw [mem_closedBall_iff_norm'] at ht
        have h5 : x = t + (x - t) := by abel
        have h6 := norm_add_le t (x - t)
        rw [← h5] at h6
        linarith
      simp only
      rw [Set.indicator_of_mem ht, image_eq_zero_of_notMem_tsupport h2]
      simp
    · simp only
      rw [Set.indicator_of_notMem ht]
      have h2 : cutoff R t ^ 2 ≤ 1 := pow_le_one₀ (cutoff_nonneg R t) (cutoff_le_one R t)
      nlinarith [sq_nonneg (φ t)]
  rw [integral_sub hi i1] at h1
  linarith

lemma nearby_le {φ : Pos 3 → ℝ} (hφ : MemLp φ 2 volume) (x : Pos 3) : nearby φ x ≤ ∫ t, φ t ^ 2 :=
  setIntegral_le_integral hφ.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

end PhyslibColdAtoms.DiluteGas
