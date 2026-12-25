/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EnergySpace
import PhyslibColdAtoms.Scattering.UnitaryFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Every start has exactly one motion

## Overview

A motion with the energy `T - β` solves `i Φ' = c (T - β) Φ` on average over the nice functions, and its mean over any
stretch of time is a limit of nice functions in the energy norm. `UnitaryFlow` gives one for every start. The mean of
the difference of two motions with the same start keeps its norm, which is zero, so there is no other.

## Key results

* `EnergyOn.IsMotion` : a motion.
* `EnergyOn.IsMotion.eq_of_start` : **a start has at most one motion**.
* `EnergyOn.exists_motion` : **every start has a motion**, and all of them together are a unitary flow.
* `EnergyOn.mean_eq_zero` : the step behind it, for families that are continuous only in each of their products.
-/

namespace PhyslibColdAtoms.Scattering

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace EnergyOn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Type*} [AddCommGroup D] [Module ℂ D]
  (E : EnergyOn H D)

/-- **A motion** with the energy `T - β`, `i Φ' = c (T - β) Φ`: it is continuous in time, the equation holds on average
over the nice functions, and its average over any stretch of time is a limit of nice functions in the energy norm. -/
structure IsMotion (β c : ℝ) (Φ : ℝ → H) : Prop where
  continuous : Continuous Φ
  equation : ∀ z t, HasDerivAt (fun t => ⟪E.ι z, Φ t⟫_ℂ) (-(Complex.I * c) * ⟪E.T z - (β : ℂ) • E.ι z, Φ t⟫_ℂ) t
  average : ∀ a b, E.IsLimit (∫ s in a..b, Φ s)

lemma hasDerivAt_inner_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : ℝ → H} {f' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) (h : H) : HasDerivAt (fun t => ⟪h, f t⟫_ℂ) ⟪h, f'⟫_ℂ t :=
  ((innerSL ℂ h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

variable [CompleteSpace H] {E} {β c : ℝ}

omit [CompleteSpace H] in
/-- The mean of a motion over a stretch of time solves the equation with its two ends as the source. -/
lemma mean_equation (hc : c ≠ 0) {W : ℝ → H} {X : ℝ → H} (hX : ∀ h t, HasDerivAt (fun t => ⟪h, X t⟫_ℂ) ⟪h, W t⟫_ℂ t) {a : ℝ}
    (h0 : X a = 0)
    (he : ∀ z t, HasDerivAt (fun t => ⟪E.ι z, W t⟫_ℂ) (-(Complex.I * c) * ⟪E.T z - (β : ℂ) • E.ι z, W t⟫_ℂ) t) (t : ℝ) (z : D) :
    ⟪E.T z, X t⟫_ℂ = ⟪E.ι z, (β : ℂ) • X t + (Complex.I / c) • (W t - W a)⟫_ℂ := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h1 : ∀ t, HasDerivAt (fun t => ⟪E.ι z, W t⟫_ℂ - -(Complex.I * c) * ⟪E.T z - (β : ℂ) • E.ι z, X t⟫_ℂ) 0 t := fun t => by
    convert (he z t).sub ((hX (E.T z - (β : ℂ) • E.ι z) t).const_mul (-(Complex.I * c))) using 1; ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t a
  simp only [h0, inner_zero_right, mul_zero, sub_zero] at h2
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at h2
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right]
  field_simp
  linear_combination -Complex.I * h2 + (⟪E.T z, X t⟫_ℂ - β * ⟪E.ι z, X t⟫_ℂ) * c * Complex.I_sq

/-- The mean of a motion over a stretch of time, from its two ends. -/
lemma mean_eq_resolvent (hc : c ≠ 0) {W : ℝ → H} {X : ℝ → H} (hX : ∀ h t, HasDerivAt (fun t => ⟪h, X t⟫_ℂ) ⟪h, W t⟫_ℂ t) {a : ℝ}
    (h0 : X a = 0) (hl : ∀ t, E.IsLimit (X t))
    (he : ∀ z t, HasDerivAt (fun t => ⟪E.ι z, W t⟫_ℂ) (-(Complex.I * c) * ⟪E.T z - (β : ℂ) • E.ι z, W t⟫_ℂ) t) (t : ℝ) :
    X t = E.resolvent ((β : ℂ) • X t + (Complex.I / c) • (W t - W a)) :=
  E.eq_resolvent (hl t) (mean_equation hc hX h0 he t)

/-- **Nothing starts from nothing**: a mean that solves the equation and starts at zero stays zero. -/
lemma mean_eq_zero (hc : c ≠ 0) {W : ℝ → H} {X : ℝ → H} (hX : ∀ h t, HasDerivAt (fun t => ⟪h, X t⟫_ℂ) ⟪h, W t⟫_ℂ t) {a : ℝ}
    (h0 : X a = 0) (hL : ∀ t, ∃ K, ∀ᶠ s in 𝓝 t, ‖X s - X t‖ ≤ K * |s - t|)
    (hR : ∀ t, X t = E.resolvent ((β : ℂ) • X t + (Complex.I / c) • W t)) (t : ℝ) : X t = 0 := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hre : ∀ t, (⟪X t, W t⟫_ℂ).re = 0 := fun t => by
    obtain ⟨g, hg⟩ : ∃ g, g = (β : ℂ) • X t + (Complex.I / c) • W t := ⟨_, rfl⟩
    have h1 : (⟪X t, g⟫_ℂ).im = 0 := by
      have h2 : conj ⟪X t, g⟫_ℂ = ⟪X t, g⟫_ℂ := by
        rw [inner_conj_symm, hR t, ← hg, ← E.resolvent_symm]
      exact Complex.conj_eq_iff_im.1 h2
    rw [hg, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h3 : ((β : ℂ) * ((‖X t‖ : ℝ) : ℂ) ^ 2 + Complex.I / c * ⟪X t, W t⟫_ℂ).im = (⟪X t, W t⟫_ℂ).re / c := by
      rw [show (β : ℂ) * ((‖X t‖ : ℝ) : ℂ) ^ 2 = ((β * ‖X t‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show Complex.I / c * ⟪X t, W t⟫_ℂ = Complex.I * (⟪X t, W t⟫_ℂ / (c : ℂ)) by ring, Complex.add_im, Complex.ofReal_im,
        Complex.I_mul_im, Complex.div_ofReal_re, zero_add]
    have h4 : (⟪X t, W t⟫_ℂ).re / c = 0 := h3.symm.trans h1
    exact (div_eq_zero_iff.1 h4).resolve_right hc
  have hd : ∀ t, HasDerivAt (fun t => ‖X t‖ ^ 2) 0 t := fun t => by
    obtain ⟨K, hK⟩ := hL t
    have h1 : HasDerivAt (fun s => 2 * (⟪X t, X s⟫_ℂ).re - ‖X t‖ ^ 2) 0 t := by
      have h2 : HasDerivAt (fun s => (⟪X t, X s⟫_ℂ).re) (⟪X t, W t⟫_ℂ).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hX (X t) t)
      convert (h2.const_mul 2).sub_const (‖X t‖ ^ 2) using 1
      rw [hre t, mul_zero]
    have h3 : HasDerivAt (fun s => ‖X s - X t‖ ^ 2) 0 t := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [sub_self, norm_zero, smul_zero, sub_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => (s - t) ^ 2) ?_ ?_
      · refine Asymptotics.IsBigO.of_bound (K ^ 2) ?_
        filter_upwards [hK] with s hs
        rw [Real.norm_of_nonneg (by simp), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (s - t), ← mul_pow]
        simpa using pow_le_pow_left₀ (norm_nonneg _) hs 2
      · have h1 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
        simpa [sq] using ((Asymptotics.isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 h1))
    convert h1.add h3 using 1
    · funext s
      have := @norm_sub_sq ℂ _ _ _ _ (X s) (X t)
      have h5 : RCLike.re ⟪X s, X t⟫_ℂ = (⟪X t, X s⟫_ℂ).re := by rw [← inner_conj_symm]; exact Complex.conj_re _
      rw [h5] at this
      simp only [Pi.add_apply]
      linarith
    · simp
  have h1 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t a
  simp only [h0, norm_zero] at h1
  simpa using h1

omit [CompleteSpace H] in
/-- A vector is as long as its largest product with a unit vector. -/
lemma norm_le_of_inner {v : H} {C : ℝ} (hC : 0 ≤ C) (h : ∀ w, ‖⟪w, v⟫_ℂ‖ ≤ C * ‖w‖) : ‖v‖ ≤ C := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact hC
  have h1 := h v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hv)

/-- **The mean over a stretch of time** of a family that is continuous only in each of its products. -/
lemma exists_weak_integral {W : ℝ → H} (hW : ∀ h, Continuous fun t => ⟪h, W t⟫_ℂ) {a t M : ℝ} (hM : ∀ s ∈ uIcc a t, ‖W s‖ ≤ M) :
    ∃ X : H, ∀ h, ⟪h, X⟫_ℂ = ∫ s in a..t, ⟪h, W s⟫_ℂ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a left_mem_uIcc)
  have hW' : ∀ h, Continuous fun s => ⟪W s, h⟫_ℂ := fun h => by
    exact (Complex.continuous_conj.comp (hW h)).congr fun s => inner_conj_symm _ _
  obtain ⟨f, hf⟩ : ∃ f : H →L[ℂ] ℂ, ∀ h, f h = ∫ s in a..t, ⟪W s, h⟫_ℂ := by
    refine ⟨LinearMap.mkContinuous { toFun := fun h => ∫ s in a..t, ⟪W s, h⟫_ℂ, map_add' := fun h h' => ?_, map_smul' := fun k h => ?_ }
      (M * |t - a|) fun h => ?_, fun h => rfl⟩
    · simp only [inner_add_right]
      exact intervalIntegral.integral_add ((hW' h).intervalIntegrable _ _) ((hW' h').intervalIntegrable _ _)
    · simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
      exact intervalIntegral.integral_const_mul _ _
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖h‖) fun s hs => ?_).trans (le_of_eq (by ring))
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM s (uIoc_subset_uIcc hs)) (norm_nonneg _))
  refine ⟨(InnerProductSpace.toDual ℂ H).symm f, fun h => ?_⟩
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, hf]
  have h1 := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm ((hW' h).intervalIntegrable (μ := volume) a t)
  refine h1.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
  exact inner_conj_symm _ _

lemma weak_deriv_integral {Φ : ℝ → H} (hΦ : Continuous Φ) (a : ℝ) (h : H) (t : ℝ) :
    HasDerivAt (fun t => ⟪h, ∫ s in a..t, Φ s⟫_ℂ) ⟪h, Φ t⟫_ℂ t :=
  hasDerivAt_inner_left (hΦ.integral_hasStrictDerivAt a t).hasDerivAt h

/-- The mean of a motion over a stretch of time. -/
lemma IsMotion.integral_eq {Φ : ℝ → H} (h : E.IsMotion β c Φ) (hc : c ≠ 0) (a t : ℝ) :
    ∫ s in a..t, Φ s = E.resolvent ((β : ℂ) • (∫ s in a..t, Φ s) + (Complex.I / c) • (Φ t - Φ a)) :=
  mean_eq_resolvent hc (weak_deriv_integral h.continuous a) intervalIntegral.integral_same (h.average a) h.equation t

/-- The means of a motion from the time `0` on, and what is known of them. -/
lemma IsMotion.exists_mean {Φ : ℝ → H} (h : E.IsMotion β c Φ) (hc : c ≠ 0) : ∃ Y : ℝ → H, Y 0 = 0 ∧
    (∀ g t, HasDerivAt (fun t => ⟪g, Y t⟫_ℂ) ⟪g, Φ t⟫_ℂ t) ∧
    (∀ t, Y t = E.resolvent ((β : ℂ) • Y t + (Complex.I / c) • (Φ t - Φ 0))) ∧
    ∀ t, ∃ K, ∀ᶠ s in 𝓝 t, ‖Y s - Y t‖ ≤ K * |s - t| := by
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, Φ s, intervalIntegral.integral_same, weak_deriv_integral h.continuous 0,
    h.integral_eq hc 0, fun t => ?_⟩
  obtain ⟨K, hK⟩ := (h.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.isBigO_sub.bound
  exact ⟨K, hK⟩

/-- **A start has at most one motion.** -/
theorem IsMotion.eq_of_start {Φ Φ' : ℝ → H} (h : E.IsMotion β c Φ) (h' : E.IsMotion β c Φ') (hc : c ≠ 0) {a : ℝ}
    (h0 : Φ a = Φ' a) (t : ℝ) : Φ t = Φ' t := by
  have hcd := h.continuous.sub h'.continuous
  have hi : ∀ Φ : ℝ → H, Continuous Φ → ∀ a t, IntervalIntegrable Φ volume a t := fun Φ hΦ a t => hΦ.intervalIntegrable a t
  have hs : ∀ t, ∫ s in a..t, (Φ - Φ') s = (∫ s in a..t, Φ s) - ∫ s in a..t, Φ' s := fun t =>
    intervalIntegral.integral_sub (hi _ h.continuous a t) (hi _ h'.continuous a t)
  have h1 := mean_eq_zero (E := E) (β := β) (W := Φ - Φ') hc (weak_deriv_integral hcd a) intervalIntegral.integral_same
    (fun t => ?_) (fun t => ?_)
  · have h2 := (hcd.integral_hasStrictDerivAt a t).hasDerivAt
    have h3 : (fun t => ∫ s in a..t, (Φ - Φ') s) = fun _ => 0 := funext h1
    rw [h3] at h2
    exact sub_eq_zero.1 (h2.unique (hasDerivAt_const t 0))
  · have h2 := (hcd.integral_hasStrictDerivAt a t).hasDerivAt.isBigO_sub
    obtain ⟨K, hK⟩ := h2.bound
    exact ⟨K, hK⟩
  · rw [hs t]
    conv_lhs => rw [h.integral_eq hc, h'.integral_eq hc, ← map_sub]
    congr 1
    rw [Pi.sub_apply, h0]
    module

/-- **Every start has a motion**: a unitary flow in time. -/
theorem exists_motion (E : EnergyOn H D) (β : ℝ) {c : ℝ} (hc : c ≠ 0) : ∃ U : ℝ → H →L[ℂ] H, (∀ x, U 0 x = x) ∧
    (∀ s t x, U s (U t x) = U (s + t) x) ∧ (∀ t x, ‖U t x‖ = ‖x‖) ∧ ∀ x, E.IsMotion β c fun t => U t x := by
  obtain ⟨V, hV0, hVa, hVn, hVc, hVR, hVd⟩ := exists_flow E.isSelfAdjoint_resolvent E.denseRange_resolvent
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, ∀ t, p t = Complex.exp ((c * β * t : ℝ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hp0 : p 0 = 1 := by simp [hp]
  have hpa : ∀ s t, p s * p t = p (s + t) := fun s t => by rw [hp, hp, hp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hpn : ∀ t, ‖p t‖ = 1 := fun t => by rw [hp]; exact Complex.norm_exp_ofReal_mul_I _
  have hpd : ∀ t, HasDerivAt p (Complex.I * c * β * p t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => ((c * β * t : ℝ) : ℂ) * Complex.I) (((c * β * 1 : ℝ) : ℂ) * Complex.I) t :=
      (((hasDerivAt_id t).const_mul (c * β)).ofReal_comp).mul_const _
    have h2 := h1.cexp
    rw [show p = fun t : ℝ => Complex.exp ((c * β * t : ℝ) * Complex.I) from funext hp]
    convert h2 using 1; push_cast; ring
  have hcont : ∀ x, Continuous fun t => p t • V (c * t) x := fun x =>
    (continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt).smul ((hVc x).comp (by fun_prop))
  have hd : ∀ x t, HasDerivAt (fun t => E.resolvent (p t • V (c * t) x))
      ((Complex.I * c * β) • E.resolvent (p t • V (c * t) x) - (Complex.I * c) • (p t • V (c * t) x)) t := fun x t => by
    have h1 : HasDerivAt (fun t => E.resolvent (V (c * t) x)) (c • (-Complex.I • V (c * t) x)) t := by
      have h2 : HasDerivAt (fun t : ℝ => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
      exact (hVd x (c * t)).scomp t h2
    simp only [map_smul]
    convert (hpd t).smul h1 using 1
    rw [← Complex.coe_smul c]
    module
  refine ⟨fun t => p t • V (c * t), fun x => ?_, fun s t x => ?_, fun t x => ?_, fun x => ⟨hcont x, fun z t => ?_, fun a b => ?_⟩⟩
  · show p 0 • V (c * 0) x = x
    rw [hp0, mul_zero, hV0, one_smul]
  · show p s • V (c * s) (p t • V (c * t) x) = p (s + t) • V (c * (s + t)) x
    rw [map_smul, hVa, smul_smul, hpa, mul_add]
  · show ‖p t • V (c * t) x‖ = ‖x‖
    rw [norm_smul, hpn, one_mul, hVn]
  · show HasDerivAt (fun t => ⟪E.ι z, p t • V (c * t) x⟫_ℂ) (-(Complex.I * c) * ⟪E.T z - (β : ℂ) • E.ι z, p t • V (c * t) x⟫_ℂ) t
    have h1 : ∀ y, ⟪E.ι z, y⟫_ℂ = ⟪E.T z, E.resolvent y⟫_ℂ := fun y => by rw [← resolvent_symm, resolvent_T]
    simp only [h1]
    convert hasDerivAt_inner_left (hd x t) (E.T z) using 1
    generalize p t • V (c * t) x = y
    rw [inner_sub_right, inner_smul_right, inner_smul_right, ← h1]
    simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    ring
  · show E.IsLimit (∫ s in a..b, p s • V (c * s) x)
    have hc1 : Continuous fun t => (Complex.I * c * β) • E.resolvent (p t • V (c * t) x) :=
      (E.resolvent.continuous.comp (hcont x)).const_smul _
    have hc2 : Continuous fun t => (Complex.I * c) • (p t • V (c * t) x) := (hcont x).const_smul _
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t) ((hc1.sub hc2).intervalIntegrable a b)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b), intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      ContinuousLinearMap.intervalIntegral_comp_comm _ ((hcont x).intervalIntegrable a b)] at h1
    obtain ⟨X, hX⟩ : ∃ X, X = ∫ s in a..b, p s • V (c * s) x := ⟨_, rfl⟩
    rw [← hX] at h1 ⊢
    have h2 : X = E.resolvent ((β : ℂ) • X + (Complex.I / c) • (p b • V (c * b) x - p a • V (c * a) x)) := by
      rw [map_add, map_smul, map_smul, map_sub, ← h1, smul_sub, smul_smul, smul_smul]
      rw [show Complex.I / c * (Complex.I * c * β) = -β by field_simp; rw [Complex.I_sq]; ring,
        show Complex.I / c * (Complex.I * c) = -1 by field_simp; rw [Complex.I_sq]]
      module
    rw [h2]; exact E.isLimit_resolvent _

end EnergyOn
end PhyslibColdAtoms.Scattering
