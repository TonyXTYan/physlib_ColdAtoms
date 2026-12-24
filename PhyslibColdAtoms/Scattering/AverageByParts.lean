/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Rademacher
import PhyslibColdAtoms.Scattering.WeakWave

/-!
# A solution of the equation solves it on average

## Overview

A function whose slope has bounded slopes itself, close to every point, and that solves `Δg = W g` at
almost every point beyond the core, solves it on average: integrate by parts twice. The potential may
jump, so `g` need not have a continuous second derivative.

## Key results

* `solvesOnAverage_of_ae` : the statement above.
* `solvesOnAverage_of_contDiffAt` : the same for a classical solution with complex values.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff Laplacian NNReal

/-- A function with bounded slopes close to every point, and zero far away, has bounded slopes. -/
private lemma exists_lipschitz {H : Space3 → ℝ} (hK : HasCompactSupport H)
    (hH : ∀ x, ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t H C) : ∃ C, LipschitzWith C H := by
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall (0 : Space3)
  have hloc : LocallyLipschitzOn (closedBall (0 : Space3) (R + 1)) H := fun x _ => by
    obtain ⟨C, hC⟩ := hH x
    obtain ⟨t, ht, hb⟩ := hC.exists_mem_of_smallSets
    refine ⟨Real.toNNReal C, t, mem_nhdsWithin_of_mem_nhds ht, LipschitzOnWith.of_dist_le_mul
      fun y hy z hz => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (hb.lip y hy z hz).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  obtain ⟨K, hKL⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space3) (R + 1)).exists_bound_of_continuousOn
    hKL.continuousOn
  have h0 : ∀ x, x ∉ closedBall (0 : Space3) R → H x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  -- one point far away
  have key : ∀ x y, y ∉ closedBall (0 : Space3) (R + 1) →
      dist (H x) (H y) ≤ max (K : ℝ) |M| * dist x y := fun x y hy => by
    have hy0 : H y = 0 := h0 y fun h => hy (closedBall_subset_closedBall (by linarith) h)
    by_cases hx : x ∈ closedBall (0 : Space3) R
    · rw [hy0, dist_zero_right]
      have h1 : 1 ≤ dist x y := by
        rw [mem_closedBall, not_le] at hy
        rw [mem_closedBall] at hx
        have := dist_triangle y x 0
        rw [dist_comm y x] at this
        linarith
      calc ‖H x‖ ≤ |M| := (hM x (closedBall_subset_closedBall (by linarith) hx)).trans (le_abs_self M)
        _ ≤ max (K : ℝ) |M| * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ _ := by gcongr
    · rw [h0 x hx, hy0, dist_self]; positivity
  refine ⟨Real.toNNReal (max K |M|), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  by_cases hy : y ∈ closedBall (0 : Space3) (R + 1)
  · by_cases hx : x ∈ closedBall (0 : Space3) (R + 1)
    · exact (hKL.dist_le_mul x hx y hy).trans (by gcongr; exact le_max_left _ _)
    · rw [dist_comm, dist_comm x y]; exact key y x hx
  · exact key x y hy

/-- The slope of such a function has the integral zero. -/
private lemma integral_lineDeriv {H : Space3 → ℝ} (hK : HasCompactSupport H) {C : ℝ≥0}
    (hH : LipschitzWith C H) (v : Space3) :
    Integrable (fun x => lineDeriv ℝ H x v) ∧ ∫ x, lineDeriv ℝ H x v = 0 := by
  constructor
  · refine (integrableOn_iff_integrable_of_support_subset (s := tsupport H) fun x hx => ?_).1
      ((hH.locallyIntegrable_lineDeriv v).integrableOn_isCompact hK)
    by_contra h1
    refine hx ?_
    have h2 : H =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    refine h2.lineDeriv_eq.trans ?_
    simp [lineDeriv]
  · have h := (LipschitzWith.const (α := Space3) (1 : ℝ)).integral_lineDeriv_mul_eq (μ := volume) hH hK (-v)
    simp only [neg_neg, mul_one] at h
    rw [← h]
    simp [lineDeriv]

private lemma exists_boundedLip_mul {f g : Space3 → ℝ} {x : Space3}
    (hf : ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t f C)
    (hg : ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t g C) :
    ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t (fun y => f y * g y) C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  exact ⟨2 * C * C', (hC.and hC').mono fun t ht => ht.1.smul ht.2⟩

private lemma exists_boundedLip_apply {f : Space3 → Space3 →L[ℝ] ℝ} {x : Space3} (v : Space3)
    (hf : ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t f C) :
    ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t (fun y => f y v) C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖v‖ * C, hC.mono fun t ht => ht.clm (ContinuousLinearMap.apply ℝ ℝ v) (fun A => ?_)
    (norm_nonneg _)⟩
  rw [mul_comm]
  exact A.le_opNorm v

/-- **By parts, twice.** A function with a slope that has bounded slopes itself, close to every point
beyond the radius `c`, and that solves `Δg = Wg` at almost every point there, solves it on average. -/
theorem solvesOnAverage_of_ae {W : ℝ → ℝ} {c : ℝ} {g : Space3 → ℝ}
    (hd : ∀ x, c < ‖x‖ → DifferentiableAt ℝ g x)
    (hD : ∀ x, c < ‖x‖ → ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t (fderiv ℝ g) C)
    (he : ∀ᵐ x, c < ‖x‖ → DifferentiableAt ℝ (fderiv ℝ g) x ∧ (Δ g) x = W ‖x‖ * g x) :
    SolvesOnAverage W c g := by
  intro ζ hζ
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ Space3 := ⟨_, rfl⟩
  have hΩ : IsOpen {x : Space3 | c < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hζ1 : ContDiff ℝ 1 ζ := contDiff_infty.1 hζ.smooth 1
  have hζ2 : ContDiff ℝ 1 (fderiv ℝ ζ) := (contDiff_infty.1 hζ.smooth 2).fderiv_right (m := 1) (by norm_num)
  have hg1 : ∀ x, c < ‖x‖ → ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t g C := fun x hx => by
    obtain ⟨C, hC⟩ := hD x hx
    obtain ⟨t, ht, hbt⟩ := hC.exists_mem_of_smallSets
    have h1 : ContDiffAt ℝ 1 g x := by
      rw [contDiffAt_one_iff]
      refine ⟨fderiv ℝ g, t ∩ {x | c < ‖x‖}, inter_mem ht (hΩ.mem_nhds hx), ?_, fun y hy =>
        (hd y hy.2).hasFDerivAt⟩
      have h2 : LipschitzOnWith (Real.toNNReal C) (fderiv ℝ g) t := LipschitzOnWith.of_dist_le_mul
        fun y hy z hz => by
          rw [dist_eq_norm, dist_eq_norm]
          exact (hbt.lip y hy z hz).trans
            (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
      exact h2.continuousOn.mono inter_subset_left
    obtain ⟨C, -, h⟩ := BoundedLip.exists_of_contDiffAt h1
    exact ⟨C, h⟩
  -- away from the support everything is zero
  have hzero : ∀ {H : Space3 → ℝ}, (∀ x, x ∉ tsupport ζ → H =ᶠ[𝓝 x] fun _ => 0) →
      (∀ x ∈ tsupport ζ, ∃ C : ℝ, ∀ᶠ t in (𝓝 x).smallSets, BoundedLip t H C) →
      HasCompactSupport H ∧ ∃ C, LipschitzWith C H := fun {H} h0 h1 => by
    have hs : HasCompactSupport H := HasCompactSupport.of_support_subset_isCompact hζ.compact
      fun x hx => by
        by_contra h2
        exact hx (h0 x h2).self_of_nhds
    refine ⟨hs, exists_lipschitz hs fun x => ?_⟩
    by_cases hx : x ∈ tsupport ζ
    · exact h1 x hx
    · refine ⟨0, (eventually_smallSets_subset.2 (h0 x hx)).mono fun t ht => ⟨fun y hy => ?_,
        fun y hy z hz => ?_⟩⟩
      · have h2 : H y = 0 := ht hy
        rw [h2]; simp
      · have h2 : H y = 0 := ht hy
        have h3 : H z = 0 := ht hz
        rw [h2, h3]; simp
  have hev : ∀ x, x ∉ tsupport ζ → ζ =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 hx
  have hev' : ∀ x, x ∉ tsupport ζ → fderiv ℝ ζ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [(hev x hx).eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]; simp
  have hA := fun i => hzero (H := fun x => fderiv ℝ ζ x (b i) * g x)
    (fun x hx => by filter_upwards [hev' x hx] with y hy; rw [hy]; simp)
    (fun x hx => exists_boundedLip_mul (exists_boundedLip_apply (b i)
      ((BoundedLip.exists_of_contDiffAt hζ2.contDiffAt).imp fun C h => h.2)) (hg1 x (hζ.beyond hx)))
  have hB := fun i => hzero (H := fun x => ζ x * fderiv ℝ g x (b i))
    (fun x hx => by filter_upwards [hev x hx] with y hy; rw [hy]; simp)
    (fun x hx => exists_boundedLip_mul
      ((BoundedLip.exists_of_contDiffAt hζ1.contDiffAt).imp fun C h => h.2)
      (exists_boundedLip_apply (b i) (hD x (hζ.beyond hx))))
  have iA := fun i => integral_lineDeriv (hA i).1 (hA i).2.choose_spec (b i)
  have iB := fun i => integral_lineDeriv (hB i).1 (hB i).2.choose_spec (b i)
  have hsum : ∫ x, ∑ i, (lineDeriv ℝ (fun x => fderiv ℝ ζ x (b i) * g x) x (b i) -
      lineDeriv ℝ (fun x => ζ x * fderiv ℝ g x (b i)) x (b i)) = 0 := by
    refine (integral_finsetSum _ fun i _ => (iA i).1.sub (iB i).1).trans ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (integral_sub (iA i).1 (iB i).1).trans ?_
    rw [(iA i).2, (iB i).2, sub_zero]
  rw [← hsum]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  by_cases hxs : x ∈ tsupport ζ
  · obtain ⟨h1, h2⟩ := hx (hζ.beyond hxs)
    have dζ : HasFDerivAt ζ (fderiv ℝ ζ x) x := (hζ1.differentiable (by norm_num) x).hasFDerivAt
    have dg : HasFDerivAt g (fderiv ℝ g x) x := (hd x (hζ.beyond hxs)).hasFDerivAt
    have dζ2 : HasFDerivAt (fderiv ℝ ζ) (fderiv ℝ (fderiv ℝ ζ) x) x :=
      (hζ2.differentiable (by norm_num) x).hasFDerivAt
    have eA : ∀ i, lineDeriv ℝ (fun x => fderiv ℝ ζ x (b i) * g x) x (b i) =
        fderiv ℝ ζ x (b i) * fderiv ℝ g x (b i) + g x * fderiv ℝ (fderiv ℝ ζ) x (b i) (b i) := fun i => by
      have h3 := ((dζ2.clm_apply (hasFDerivAt_const (b i) x)).mul dg)
      refine (h3.hasLineDerivAt (b i)).lineDeriv.trans ?_
      simp
    have eB : ∀ i, lineDeriv ℝ (fun x => ζ x * fderiv ℝ g x (b i)) x (b i) =
        ζ x * fderiv ℝ (fderiv ℝ g) x (b i) (b i) + fderiv ℝ g x (b i) * fderiv ℝ ζ x (b i) := fun i => by
      have h3 := (dζ.mul (h1.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)))
      refine (h3.hasLineDerivAt (b i)).lineDeriv.trans ?_
      simp
    have e1 := laplacian_eq_sum (f := ζ) x
    have e2 := laplacian_eq_sum (f := g) x
    rw [h2, ← hb] at e2
    rw [← hb] at e1
    simp only [eA, eB]
    rw [smul_eq_mul, sub_mul, e1, show W ‖x‖ * ζ x * g x = ζ x * (W ‖x‖ * g x) by ring, e2,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxs
    rw [laplacian_eq_zero_of_notMem hxs, h1, mul_zero, sub_zero, zero_smul]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    have h3 : (fun x => fderiv ℝ ζ x (b i) * g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hev' x hxs] with y hy; rw [hy]; simp
    have h4 : (fun x => ζ x * fderiv ℝ g x (b i)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hev x hxs] with y hy; rw [hy]; simp
    rw [h3.lineDeriv_eq, h4.lineDeriv_eq]
    simp [lineDeriv]

/-- **A classical solution is a solution on average**: `ψ` with two continuous derivatives and
`Δψ = Wψ` at every point beyond the radius `c`. -/
theorem solvesOnAverage_of_contDiffAt {W : ℝ → ℝ} {c M : ℝ} (hW : BoundedBy W M) {ψ : Space3 → ℂ}
    (hψ : ∀ x, c < ‖x‖ → ContDiffAt ℝ 2 ψ x)
    (he : ∀ x, c < ‖x‖ → (Δ ψ) x = (W ‖x‖ : ℝ) * ψ x) : SolvesOnAverage W c ψ := by
  have key : ∀ A : ℂ →L[ℝ] ℝ, SolvesOnAverage W c fun x => A (ψ x) := fun A => by
    have h1 : ∀ x, c < ‖x‖ → ContDiffAt ℝ 2 (fun x => A (ψ x)) x := fun x hx =>
      A.contDiff.contDiffAt.comp x (hψ x hx)
    have h2 : ∀ x, c < ‖x‖ → ContDiffAt ℝ 1 (fderiv ℝ fun x => A (ψ x)) x := fun x hx =>
      (h1 x hx).fderiv_right (by norm_num)
    refine solvesOnAverage_of_ae (fun x hx => (h1 x hx).differentiableAt (by norm_num))
      (fun x hx => (BoundedLip.exists_of_contDiffAt (h2 x hx)).imp fun C h => h.2)
      (ae_of_all _ fun x hx => ⟨(h2 x hx).differentiableAt (by norm_num), ?_⟩)
    have h3 : (Δ fun x => A (ψ x)) x = A ((Δ ψ) x) := (hψ x hx).laplacian_CLM_comp_left
    rw [h3, he x hx, ← Complex.real_smul, map_smul, smul_eq_mul]
  intro ζ hζ
  have hc : ContinuousOn ψ {x | c < ‖x‖} := fun x hx => (hψ x hx).continuousAt.continuousWithinAt
  have hi := hζ.integrable hW hc
  have r1 := ContinuousLinearMap.integral_comp_comm Complex.reCLM hi
  have r2 := ContinuousLinearMap.integral_comp_comm Complex.imCLM hi
  simp only [map_smul] at r1 r2
  rw [key Complex.reCLM ζ hζ] at r1
  rw [key Complex.imCLM ζ hζ] at r2
  exact Complex.ext r1.symm r2.symm

end PhyslibColdAtoms.Scattering
