/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A unitary flow from the inverse of its generator

## Overview

Let `R` be a bounded self-adjoint operator whose values come close to every vector. The function `x e^{-it/x}` is
continuous, also at zero, so `R e^{-it/R}` is defined by the continuous functional calculus. It keeps the norm of
`R x`, so there is a map `U t` with `U t (R x) = R e^{-it/R} x`. These maps are the flow in time with the generator
`1/R`.

## Key results

* `damped`, `smoothed` : `x e^{-it/x}` and `R e^{-it/R}`.
* `norm_smoothed` : `‖R e^{-it/R} x‖ = ‖R x‖`.
* `hasDerivAt_smoothed` : the slope of `R² e^{-it/R} x` in time is `-i R e^{-it/R} x`.
* `exists_flow` : **the flow**: linear, keeps the norm, adds up in time, continuous in time, and
  `i ∂(R U)/∂t = U`.
-/

namespace PhyslibColdAtoms.Scattering

open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace

/-- The phase `e^{-it/x}`. -/
noncomputable def phase (t : ℝ) (x : ℝ) : ℂ := Complex.exp ((-(t / x) : ℝ) * Complex.I)

lemma norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_zero (x : ℝ) : phase 0 x = 1 := by simp [phase]

lemma phase_mul (s t x : ℝ) : phase s x * phase t x = phase (s + t) x := by
  rw [phase, phase, phase, ← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_phase_mul (t x : ℝ) : conj (phase t x) * phase t x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]; simp

lemma continuousAt_phase (t : ℝ) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (phase t) x := by
  unfold phase
  exact Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id hx).neg).mul continuousAt_const)

/-- `x e^{-it/x}`, continued by zero. -/
noncomputable def damped (t : ℝ) (z : ℂ) : ℂ := z.re * phase t z.re

lemma continuous_damped (t : ℝ) : Continuous (damped t) := by
  have h : Continuous fun x : ℝ => (x : ℂ) * phase t x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, Complex.ofReal_zero, zero_mul]
      refine squeeze_zero_norm (a := fun w : ℝ => ‖w‖) (fun w => ?_) (by simpa using (continuous_norm (E := ℝ)).tendsto 0)
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real]
    · exact Complex.continuous_ofReal.continuousAt.mul (continuousAt_phase t hx)
  exact h.comp Complex.continuous_re

/-- `|e^{-iu} - 1| ≤ |u|`. -/
lemma norm_exp_sub_one_le (u : ℝ) : ‖Complex.exp (u * Complex.I) - 1‖ ≤ |u| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)
  rwa [mul_comm, Real.norm_eq_abs] at this

lemma norm_damped_sub_le (s t : ℝ) (z : ℂ) : ‖damped s z - damped t z‖ ≤ |s - t| := by
  by_cases hx : z.re = 0
  · simp [damped, hx]
  have h1 : damped s z - damped t z = z.re * (phase t z.re * (phase (s - t) z.re - 1)) := by
    rw [mul_sub, phase_mul, add_sub_cancel, mul_one, damped, damped, mul_sub]
  rw [h1, norm_mul, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |z.re| * ‖phase (s - t) z.re - 1‖ ≤ |z.re| * |-((s - t) / z.re)| :=
        mul_le_mul_of_nonneg_left (norm_exp_sub_one_le _) (abs_nonneg _)
    _ = |s - t| := by rw [abs_neg, abs_div]; field_simp

/-- `|e^{-iu} - 1 + iu| ≤ u²`. -/
lemma norm_exp_sub_one_sub_le (u : ℝ) : ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I‖ ≤ u ^ 2 := by
  have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => Complex.exp (v * Complex.I) - 1 - v * Complex.I)
      (Complex.I * (Complex.exp (v * Complex.I) - 1)) v := fun v => by
    have h1 : HasDerivAt (fun v : ℝ => (v : ℂ) * Complex.I) (1 * Complex.I) v := (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const _
    convert (h1.cexp.sub_const 1).sub h1 using 1; ring
  have h2 := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |u|)
    (f := fun v : ℝ => Complex.exp (v * Complex.I) - 1 - v * Complex.I) (fun v _ => (hd v).hasDerivWithinAt) (fun v hv => ?_)
    left_mem_uIcc right_mem_uIcc
  · simpa [sq] using h2
  · rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_exp_sub_one_le v).trans ?_
    simpa using abs_sub_left_of_mem_uIcc hv

lemma norm_damped_deriv_le (s t : ℝ) (z : ℂ) :
    ‖(z.re : ℂ) * damped s z - z.re * damped t z - (((s - t : ℝ) : ℂ) * (-Complex.I)) • damped t z‖ ≤ (s - t) ^ 2 := by
  by_cases hx : z.re = 0
  · simp only [damped, hx]; simp [sq_nonneg]
  have hx' : (z.re : ℂ) ≠ 0 := by exact_mod_cast hx
  have h1 : (z.re : ℂ) * damped s z - z.re * damped t z - (((s - t : ℝ) : ℂ) * (-Complex.I)) • damped t z =
      z.re * z.re * (phase t z.re * (phase (s - t) z.re - 1 - ((-((s - t) / z.re) : ℝ) : ℂ) * Complex.I)) := by
    have h2 : phase t z.re * phase (s - t) z.re = phase s z.re := by rw [phase_mul, add_sub_cancel]
    rw [damped, damped, smul_eq_mul, ← h2]
    push_cast
    field_simp
  rw [h1, norm_mul, norm_mul, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self]
  calc _ ≤ z.re * z.re * (-((s - t) / z.re)) ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_le _) (mul_self_nonneg _)
    _ = (s - t) ^ 2 := by field_simp

section Flow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}

private lemma continuous_re' : Continuous fun z : ℂ => (z.re : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_re

/-- `R e^{-it/R}`. -/
noncomputable def smoothed (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := cfc (damped t) R

lemma eq_cfc_re (hR : IsSelfAdjoint R) : cfc (fun z : ℂ => (z.re : ℂ)) R = R := by
  have hn : IsStarNormal R := hR.isStarNormal
  conv_rhs => rw [← cfc_id' ℂ R]
  exact cfc_congr fun z hz => (hR.mem_spectrum_eq_re hz).symm

lemma mul_smoothed (hR : IsSelfAdjoint R) (t : ℝ) :
    R * smoothed R t = cfc (fun z : ℂ => (z.re : ℂ) * damped t z) R := by
  rw [cfc_mul _ _ _ continuous_re'.continuousOn (continuous_damped t).continuousOn, eq_cfc_re hR]; rfl

lemma smoothed_mul_smoothed (hR : IsSelfAdjoint R) (s t : ℝ) : smoothed R s * smoothed R t = R * smoothed R (s + t) := by
  rw [mul_smoothed hR, smoothed, smoothed, ← cfc_mul _ _ _ (continuous_damped s).continuousOn (continuous_damped t).continuousOn]
  congr 1; funext z
  rw [damped, damped, damped, ← phase_mul]; ring

lemma smoothed_comp (hR : IsSelfAdjoint R) (s t : ℝ) (x : H) : smoothed R s (smoothed R t x) = R (smoothed R (s + t) x) :=
  congrArg (fun A : H →L[ℂ] H => A x) (smoothed_mul_smoothed hR s t)

lemma smoothed_apply_comm (t : ℝ) (x : H) (hR : IsSelfAdjoint R) : smoothed R t (R x) = R (smoothed R t x) := by
  have h : smoothed R t * R = R * smoothed R t := by
    have := cfc_commute_cfc (damped t) (fun z : ℂ => (z.re : ℂ)) R
    rw [eq_cfc_re hR] at this
    exact this
  exact congrArg (fun A : H →L[ℂ] H => A x) h

lemma smoothed_zero (hR : IsSelfAdjoint R) : smoothed R 0 = R := by
  conv_rhs => rw [← eq_cfc_re hR]
  rw [smoothed]; congr 1; funext z; rw [damped, phase_zero, mul_one]

lemma norm_smoothed (hR : IsSelfAdjoint R) (t : ℝ) (x : H) : ‖smoothed R t x‖ = ‖R x‖ := by
  have h1 : star (smoothed R t) * smoothed R t = R * R := by
    have h2 : R * R = cfc (fun z : ℂ => (z.re : ℂ) * z.re) R := by
      rw [cfc_mul _ _ _ continuous_re'.continuousOn continuous_re'.continuousOn, eq_cfc_re hR]
    rw [h2, smoothed, ← cfc_star,
      ← cfc_mul (fun z => star (damped t z)) _ _ (continuous_star.comp (continuous_damped t)).continuousOn (continuous_damped t).continuousOn]
    congr 1; funext z
    rw [damped, star_mul, Complex.star_def, Complex.conj_ofReal]
    linear_combination (z.re : ℂ) * z.re * conj_phase_mul t z.re
  have h3 : ⟪smoothed R t x, smoothed R t x⟫_ℂ = ⟪R x, R x⟫_ℂ := by
    have e1 : ⟪smoothed R t x, smoothed R t x⟫_ℂ = ⟪(star (smoothed R t) * smoothed R t) x, x⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    have e2 : ⟪R x, R x⟫_ℂ = ⟪(star R * R) x, x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    rw [e1, e2, h1, hR.star_eq]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖smoothed R t x‖ ^ 2 = ‖R x‖ ^ 2 := by exact_mod_cast h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4

lemma norm_smoothed_sub_le (s t : ℝ) (x : H) : ‖smoothed R s x - smoothed R t x‖ ≤ |s - t| * ‖x‖ := by
  have h : ‖smoothed R s - smoothed R t‖ ≤ |s - t| := by
    rw [smoothed, smoothed, ← cfc_sub _ _ _ (continuous_damped s).continuousOn (continuous_damped t).continuousOn]
    exact norm_cfc_le (abs_nonneg _) fun z _ => norm_damped_sub_le s t z
  exact ((smoothed R s - smoothed R t).le_opNorm x).trans (by gcongr)

lemma norm_cfc_comb_le (hR : IsSelfAdjoint R) {f g h : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (c : ℂ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖f z - g z - c • h z‖ ≤ C) : ‖cfc f R - cfc g R - c • cfc h R‖ ≤ C := by
  have hn : IsStarNormal R := hR.isStarNormal
  have e1 : cfc (fun z => f z - g z - c • h z) R = cfc f R - cfc g R - c • cfc h R := by
    rw [cfc_sub (fun z => f z - g z) (fun z => c • h z) R (hf.sub hg).continuousOn (hh.const_smul c).continuousOn,
      cfc_sub f g R hf.continuousOn hg.continuousOn, cfc_smul c h R hh.continuousOn]
  rw [← e1]
  exact norm_cfc_le hC fun z _ => hb z

lemma norm_smoothed_deriv_le (hR : IsSelfAdjoint R) (s t : ℝ) (x : H) :
    ‖R (smoothed R s x) - R (smoothed R t x) - ((s - t : ℝ) : ℂ) • (-Complex.I) • smoothed R t x‖ ≤ (s - t) ^ 2 * ‖x‖ := by
  have hc : ∀ t, Continuous fun z : ℂ => (z.re : ℂ) * damped t z := fun t => continuous_re'.mul (continuous_damped t)
  have h := norm_cfc_comb_le hR (hc s) (hc t) (continuous_damped t) (((s - t : ℝ) : ℂ) * (-Complex.I)) (sq_nonneg (s - t))
    (norm_damped_deriv_le s t)
  rw [← mul_smoothed hR, ← mul_smoothed hR] at h
  have h3 := (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  rw [smul_smul]
  exact h3

lemma hasDerivAt_smoothed (hR : IsSelfAdjoint R) (t : ℝ) (x : H) :
    HasDerivAt (fun t => R (smoothed R t x)) (-Complex.I • smoothed R t x) t := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => (s - t) ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound ‖x‖ (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact norm_smoothed_deriv_le hR s t x
  · have h1 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    simpa [sq] using ((Asymptotics.isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 h1))

/-- **A unitary flow from the inverse of its generator.** For a self-adjoint `R` with dense range there are maps
`U t` that keep the norm, add up in time, move every start continuously, and follow `i ∂(R U)/∂t = U`. -/
theorem exists_flow (hR : IsSelfAdjoint R) (hd : DenseRange R) : ∃ U : ℝ → H →L[ℂ] H, (∀ x, U 0 x = x) ∧
    (∀ s t x, U s (U t x) = U (s + t) x) ∧ (∀ t x, ‖U t x‖ = ‖x‖) ∧ (∀ x, Continuous fun t => U t x) ∧
    (∀ t x, R (U t x) = U t (R x)) ∧ ∀ x t, HasDerivAt (fun t => R (U t x)) (-Complex.I • U t x) t := by
  have hb : ∀ t, ∃ C, ∀ x, ‖(smoothed R t : H →ₗ[ℂ] H) x‖ ≤ C * ‖(R : H →ₗ[ℂ] H) x‖ := fun t =>
    ⟨1, fun x => by rw [one_mul]; exact (norm_smoothed hR t x).le⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → H →L[ℂ] H, ∀ t x, U t (R x) = smoothed R t x :=
    ⟨fun t => (smoothed R t : H →ₗ[ℂ] H).extendOfNorm (R : H →ₗ[ℂ] H), fun t x =>
      LinearMap.extendOfNorm_eq (e := (R : H →ₗ[ℂ] H)) hd (hb t) x⟩
  have hn : ∀ t x, ‖U t x‖ = ‖x‖ := fun t => congrFun (hd.equalizer (U t).continuous.norm continuous_norm
    (funext fun x => by simp only [Function.comp_apply]; rw [hU, norm_smoothed hR]))
  have hRU : ∀ t x, R (U t x) = U t (R x) := fun t => congrFun (hd.equalizer (R.continuous.comp (U t).continuous)
    ((U t).continuous.comp R.continuous) (funext fun x => by
      simp only [Function.comp_apply]; rw [hU, hU, smoothed_apply_comm t x hR]))
  have hd2 : DenseRange fun x => R (R x) := hd.comp hd R.continuous
  have hseq : ∀ x, ∃ u : ℕ → H, Tendsto (fun n => R (u n)) atTop (𝓝 x) := fun x => by
    obtain ⟨y, hy, hx⟩ := mem_closure_iff_seq_limit.1 (hd x)
    choose u hu using hy
    exact ⟨u, by simpa only [hu] using hx⟩
  have hlim : ∀ (x : H) (u : ℕ → H), Tendsto (fun n => R (u n)) atTop (𝓝 x) →
      TendstoUniformly (fun n t => U t (R (u n))) (fun t => U t x) atTop := fun x u hu => by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hu ε hε] with n hn' t
    rw [dist_eq_norm, ← map_sub, hn, ← dist_eq_norm, dist_comm]; exact hn'
  have hcU : ∀ x, Continuous fun t => U t x := fun x => by
    obtain ⟨u, hu⟩ := hseq x
    refine (hlim x u hu).continuous (Frequently.of_forall fun n => ?_)
    simp only [hU]
    refine LipschitzWith.continuous (K := ‖u n‖₊) (LipschitzWith.of_dist_le_mul fun s t => ?_)
    rw [dist_eq_norm, Real.dist_eq, mul_comm]
    exact norm_smoothed_sub_le s t (u n)
  refine ⟨U, congrFun (hd.equalizer (U 0).continuous continuous_id
      (funext fun x => by simp only [Function.comp_apply]; rw [hU, smoothed_zero hR])),
    fun s t => ?_, hn, hcU, hRU, fun x t => ?_⟩
  · refine congrFun (hd2.equalizer ((U s).continuous.comp (U t).continuous) (U (s + t)).continuous (funext fun x => ?_))
    simp only [Function.comp_apply]
    rw [hU, smoothed_apply_comm t x hR, hU, smoothed_comp hR, hU, smoothed_apply_comm _ x hR]
  · obtain ⟨u, hu⟩ := hseq x
    refine hasDerivAt_of_tendstoUniformly (𝕜 := ℝ) (l := atTop) (f := fun n t => R (U t (R (u n))))
      (f' := fun n t => -Complex.I • U t (R (u n))) (g := fun t => R (U t x)) (g' := fun t => -Complex.I • U t x) ?_ (Eventually.of_forall fun n s => ?_) (fun s => ?_) t
    · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformly_iff.1 (hlim x u hu) ε hε] with n h t
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm]; exact h t
    · simp only [hU]; exact hasDerivAt_smoothed hR s (u n)
    · exact (R.continuous.tendsto _).comp ((hlim x u hu).tendsto_at s)

end Flow
end PhyslibColdAtoms.Scattering
