/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.ClassicalField.Gap

/-!
# How averages change in time

## Overview

For `p = h e^{-U}/Z` and a solution `h`, the average of a quantity `A` changes at the rate given by the
average of `X₀A + ℒA`, with `ℒA = ∑ₖ Dₖ (Xₖ²A - (XₖU)(XₖA))` the effect of damping and noise.

## Key results

* `hasDerivAt_average` : `d/dt ⟨A⟩ = ⟨X₀A + ℒA⟩`.
* `average_const` : a quantity that neither the motion nor any noise changes keeps its average for ever.
  So noise that conserves the number of atoms, such as energy damping alone, never brings the number to
  its thermal distribution.
* `average_eq_of_eigen` : if `X₀A + ℒA = -r(A - a)` then `⟨A⟩ - a` falls exactly like `e^{-rt}`.
-/

namespace PhyslibColdAtoms.ClassicalField

open MeasureTheory Real Finset Filter Topology
open scoped ContDiff

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] {M : Dynamics κ E}
  {U A : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- `∫ A relax(h) e^{-U} = ∫ (X₀A + ℒA) h e^{-U}`. -/
theorem integral_mul_relax (hU : Confined U) (hM : M.Regular U) (hA : A.HasTemperateGrowth)
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) (h0 : PolyBound h) (h1 : PolyBound (fderiv ℝ h))
    (h2 : PolyBound (fderiv ℝ (fderiv ℝ h))) :
    ∫ x, A x * M.relax U h x * exp (-U x) ∂μ =
      ∫ x, (along M.stream A x + M.drift U A x) * h x * exp (-U x) ∂μ := by
  have hc := fun {f : E → ℝ} (hf : f.HasTemperateGrowth) => (differentiable_of_temperate hf).continuous
  have hhd := hh.differentiable two_ne_zero
  have hAd := differentiable_of_temperate hA
  have ch : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have cA : ContDiff ℝ 1 A := hA.1.of_le (by simp)
  have bA := polyBound_of_temperate hA
  have bA1 := polyBound_fderiv hA
  -- the motion
  have s1 : PolyBound (fderiv ℝ fun x => A x * h x) := by
    rw [show (fderiv ℝ fun x => A x * h x) = fun x => A x • fderiv ℝ h x + h x • fderiv ℝ A x from
      funext fun x => fderiv_fun_mul (hAd x) (hhd x)]
    exact (bA.smul h1).add (h0.smul bA1)
  have hs := integral_stream (μ := μ) hU hM (cA.mul ch) (bA.mul h0) s1
  have hX0 := (differentiable_of_temperate hM.stream_growth).continuous
  have iS1 : Integrable (fun x => along M.stream A x * h x * exp (-U x)) μ :=
    hU.integrable_mul ((hc (temperate_along hM.stream_growth hA)).mul hh.continuous)
      ((polyBound_of_temperate (temperate_along hM.stream_growth hA)).mul h0)
  have iS2 : Integrable (fun x => A x * along M.stream h x * exp (-U x)) μ :=
    hU.integrable_mul (hAd.continuous.mul ((hh.continuous_fderiv two_ne_zero).clm_apply hX0))
      (bA.mul (polyBound_along (polyBound_of_temperate hM.stream_growth) h1))
  have hs' : ∫ x, A x * along M.stream h x * exp (-U x) ∂μ =
      -∫ x, along M.stream A x * h x * exp (-U x) ∂μ := by
    rw [eq_neg_iff_add_eq_zero, ← integral_add iS2 iS1, ← hs]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [along_mul (hAd x) (hhd x)]; ring)
  -- damping and noise
  have key : ∀ k, Integrable (fun x => A x * (along (M.dir k) (along (M.dir k) h) x -
        along (M.dir k) U x * along (M.dir k) h x) * exp (-U x)) μ ∧
      Integrable (fun x => (along (M.dir k) (along (M.dir k) A) x -
        along (M.dir k) U x * along (M.dir k) A x) * h x * exp (-U x)) μ ∧
      ∫ x, A x * (along (M.dir k) (along (M.dir k) h) x -
        along (M.dir k) U x * along (M.dir k) h x) * exp (-U x) ∂μ =
      ∫ x, (along (M.dir k) (along (M.dir k) A) x -
        along (M.dir k) U x * along (M.dir k) A x) * h x * exp (-U x) ∂μ := fun k => by
    have hX := hM.dir_growth k
    have hXc := (differentiable_of_temperate hX).continuous
    have bX := polyBound_of_temperate hX
    have cH := contDiff_along hX hh
    have bH := polyBound_along bX h1
    have bH1 := polyBound_fderiv_along hX hh h1 h2
    have tA := temperate_along hX hA
    have tAA := temperate_along hX tA
    have tU := temperate_along hX hU.growth
    refine ⟨hU.integrable_mul (hAd.continuous.mul (((cH.continuous_fderiv one_ne_zero).clm_apply
        hXc).sub ((hc tU).mul cH.continuous))) (bA.mul ((polyBound_along bX bH1).sub
          ((polyBound_of_temperate tU).mul bH))),
      hU.integrable_mul (((hc tAA).sub ((hc tU).mul (hc tA))).mul hh.continuous)
        (((polyBound_of_temperate tAA).sub ((polyBound_of_temperate tU).mul
          (polyBound_of_temperate tA))).mul h0), ?_⟩
    have e1 := integral_along_mul (μ := μ) hU hX (hM.dir_div k) cA bA bA1 cH bH bH1
    have e2 := integral_along_mul (μ := μ) hU hX (hM.dir_div k) ch h0 h1 (tA.1.of_le (by simp))
      (polyBound_of_temperate tA) (polyBound_fderiv tA)
    calc _ = ∫ x, A x * (along (M.dir k) (along (M.dir k) h) x -
          along (M.dir k) h x * along (M.dir k) U x) * exp (-U x) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
      _ = -∫ x, along (M.dir k) A x * along (M.dir k) h x * exp (-U x) ∂μ := by rw [e1, neg_neg]
      _ = -∫ x, along (M.dir k) h x * along (M.dir k) A x * exp (-U x) ∂μ := by
          simp only [mul_comm (along (M.dir k) A _)]
      _ = ∫ x, h x * (along (M.dir k) (along (M.dir k) A) x -
          along (M.dir k) A x * along (M.dir k) U x) * exp (-U x) ∂μ := by rw [e2, neg_neg]
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eL : ∀ x, A x * M.relax U h x * exp (-U x) = -(A x * along M.stream h x * exp (-U x)) +
      ∑ k, M.noise k * (A x * (along (M.dir k) (along (M.dir k) h) x -
        along (M.dir k) U x * along (M.dir k) h x) * exp (-U x)) := fun x => by
    rw [Dynamics.relax, mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by ring
  have eR : ∀ x, (along M.stream A x + M.drift U A x) * h x * exp (-U x) =
      along M.stream A x * h x * exp (-U x) + ∑ k, M.noise k * ((along (M.dir k) (along (M.dir k) A) x -
        along (M.dir k) U x * along (M.dir k) A x) * h x * exp (-U x)) := fun x => by
    rw [Dynamics.drift, add_mul, add_mul, sum_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  have iL := fun k => (key k).1.const_mul (M.noise k)
  have iR := fun k => (key k).2.1.const_mul (M.noise k)
  have iS2' : Integrable (fun x => -(A x * along M.stream h x * exp (-U x))) μ := iS2.neg
  simp only [eL, eR]
  rw [integral_add iS2' (integrable_finsetSum _ fun k _ => iL k),
    integral_add iS1 (integrable_finsetSum _ fun k _ => iR k), integral_neg, hs', neg_neg,
    integral_finsetSum _ fun k _ => iL k, integral_finsetSum _ fun k _ => iR k]
  simp only [integral_const_mul, (key _).2.2]

/-- **Change of an average**: `d/dt ∫ A h e^{-U} = ∫ (X₀A + ℒA) h e^{-U}`. -/
theorem hasDerivAt_average (hU : Confined U) (hM : M.Regular U) (hA : A.HasTemperateGrowth)
    {h : ℝ → E → ℝ} (hh : IsSolution M U h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, A x * h s x * exp (-U x) ∂μ)
      (∫ x, (along M.stream A x + M.drift U A x) * h t x * exp (-U x) ∂μ) t := by
  have hUc := hU.differentiable.continuous
  have hAc := (differentiable_of_temperate hA).continuous
  obtain ⟨k, C, hC, hb⟩ := (polyBound_of_temperate hA).loc.mul (hh.bound_relax hM hU.growth ht)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hb.and (lt_mem_nhds ht))
  have hB : Integrable (fun x : E => C * (1 + ‖x‖) ^ k * exp (-U x)) μ :=
    hU.integrable_mul (by fun_prop) ⟨k, C, fun x => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hC, Real.norm_of_nonneg (by positivity)]⟩
  have h2 := hh.smooth t ht
  have hrel : AEStronglyMeasurable (fun x => A x * M.relax U (h t) x * exp (-U x)) μ := by
    have hX := fun k => (differentiable_of_temperate (hM.dir_growth k)).continuous
    have hX0 := (differentiable_of_temperate hM.stream_growth).continuous
    have hH := fun k => (contDiff_along (hM.dir_growth k) h2)
    have hUA := fun k => (differentiable_of_temperate
      (temperate_along (hM.dir_growth k) hU.growth)).continuous
    refine Continuous.aestronglyMeasurable ((hAc.mul ?_).mul hUc.neg.rexp)
    refine ((h2.continuous_fderiv two_ne_zero).clm_apply hX0).neg.add
      (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
    exact ((hH k).continuous_fderiv one_ne_zero |>.clm_apply (hX k)).sub
      ((hUA k).mul (hH k).continuous)
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x => A x * h s x * exp (-U x))
    (F' := fun s x => A x * M.relax U (h s) x * exp (-U x)) (x₀ := t)
    (Metric.ball_mem_nhds t hr)
    (by
      filter_upwards [Metric.ball_mem_nhds t hr] with s hs
      exact ((hAc.mul (hh.smooth s (hball s hs).2).continuous).mul hUc.neg.rexp).aestronglyMeasurable)
    (hU.integrable_mul (hAc.mul h2.continuous) ((polyBound_of_temperate hA).mul (hh.bound t ht).at))
    hrel
    (Eventually.of_forall fun x s hs => by
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right ((hball s hs).1 x) (exp_pos _).le) hB
    (Eventually.of_forall fun x s hs =>
      ((hh.eqn s (hball s hs).2 x).const_mul (A x)).mul_const _)).2
  rwa [integral_mul_relax hU hM hA h2 (hh.bound t ht).at (hh.bound₁ t ht).at (hh.bound₂ t ht).at]
    at main

/-- **What no noise changes never thermalises**: if `A` has no slope along the motion and along every
direction of damping and noise, its average stays what it was. Energy damping alone keeps the number of
atoms, and with it the average of every function of that number. -/
theorem average_const (hU : Confined U) (hM : M.Regular U) (hA : A.HasTemperateGrowth)
    (h0 : ∀ x, along M.stream A x = 0) (hk : ∀ k x, along (M.dir k) A x = 0) {h : ℝ → E → ℝ}
    (hh : IsSolution M U h) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x, A x * h s x * exp (-U x) ∂μ = ∫ x, A x * h t x * exp (-U x) ∂μ := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => ∫ x, A x * h s x * exp (-U x) ∂μ) 0 t :=
    fun t ht => by
      have := hasDerivAt_average (μ := μ) hU hM hA hh ht
      have e : ∀ x, along M.stream A x + M.drift U A x = 0 := fun x => by
        rw [h0, Dynamics.drift, zero_add]
        refine sum_eq_zero fun k _ => ?_
        rw [show along (M.dir k) A = fun _ => 0 from funext (hk k), along_const]
        ring
      simpa only [e, zero_mul, integral_zero] using this
  exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [fderivWithin_of_isOpen isOpen_Ioi ht]
      ext; simp [(hd t ht).deriv]) hs ht

/-- **Exact exponential approach**: if `X₀A + ℒA = -r(A - a)`, then for a solution with total
probability one `⟨A⟩ₜ - a = e^{-r(t - s)}(⟨A⟩ₛ - a)`. -/
theorem average_eq_of_eigen (hU : Confined U) (hM : M.Regular U) (hA : A.HasTemperateGrowth) {r a : ℝ}
    (he : ∀ x, along M.stream A x + M.drift U A x = -r * (A x - a)) {h : ℝ → E → ℝ}
    (hh : IsSolution M U h) (hm : ∀ t, 0 < t → ∫ x, h t x * exp (-U x) ∂μ = partition μ U) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    mean μ U (fun x => A x * h t x) - a =
      exp (-(r * (t - s))) * (mean μ U (fun x => A x * h s x) - a) := by
  have hZ := hU.partition_pos (μ := μ)
  have hAc := (differentiable_of_temperate hA).continuous
  set y : ℝ → ℝ := fun t => mean μ U (fun x => A x * h t x) - a with hy
  have hd : ∀ t, 0 < t → HasDerivAt y (-r * y t) t := fun t ht => by
    have h1 := ((hasDerivAt_average (μ := μ) hU hM hA hh ht).div_const (partition μ U)).sub_const a
    refine h1.congr_deriv ?_
    have c1 := (hh.smooth t ht).continuous
    have b1 := (hh.bound t ht).at
    have i1 : Integrable (fun x => A x * h t x * exp (-U x)) μ :=
      hU.integrable_mul (hAc.mul c1) ((polyBound_of_temperate hA).mul b1)
    have i2 : Integrable (fun x => h t x * exp (-U x)) μ := hU.integrable_mul c1 b1
    have e : ∀ x, (along M.stream A x + M.drift U A x) * h t x * exp (-U x) =
        -r * (A x * h t x * exp (-U x)) - -r * a * (h t x * exp (-U x)) := fun x => by
      rw [he]; ring
    simp only [e]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, hm t ht]
    simp only [hy, mean]
    field_simp
    ring
  have hz : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => exp (r * t) * y t) 0 t := fun t ht => by
    have h1 : HasDerivAt (fun t => exp (r * t)) (exp (r * t) * r) t := by
      simpa using ((hasDerivAt_id t).const_mul r).exp
    refine (h1.mul (hd t ht)).congr_deriv ?_
    ring
  have hc : exp (r * t) * y t = exp (r * s) * y s :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen isOpen_Ioi ht]
        ext; simp [(hz t ht).deriv]) ht hs
  have h2 : y t = exp (-(r * t)) * (exp (r * t) * y t) := by
    rw [← mul_assoc, ← exp_add]; simp
  change y t = exp (-(r * (t - s))) * y s
  rw [h2, hc, ← mul_assoc, ← exp_add]
  congr 2
  ring

end PhyslibColdAtoms.ClassicalField
