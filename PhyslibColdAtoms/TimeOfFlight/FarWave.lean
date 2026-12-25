/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.TimeOfFlight.Cones

/-!
# The wave itself after a long flight

## Overview

`FarField` compares densities. Here is the same for the wave with its phase: after a long flight a free
wave with the spectrum `φ` is `(m/2πiħt)^{d/2} e^{iπ|x|²/L} φ(x/L)` with `L = ht/m`. So two free waves in
different descriptions can be compared at late times through their spectra.

## Key results

* `farWave` : the wave far away; `integral_norm_sq_farWave` : it holds the probability `∫ |φ|²`.
* `tendsto_farWave` : **the wave after a long flight**, `∫ |Ψ - Ψ_far|² → 0`, for any spectrum.

## Hypotheses

No interactions during the flight and no gravity. The spectrum is integrable and square integrable.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Complex FourierTransform Set
open scoped Real RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}

/-- The prefactor `(m/2πiħt)^{d/2}` of a wave that spreads. -/
noncomputable def spreadFactor (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ħ m t : ℝ) : ℂ :=
  (m / (2 * π * I * ħ * t) : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ)

/-- **The wave far away**: `(m/2πiħt)^{d/2} e^{iπ|x|²/L} φ(x/L)` with `L = ht/m`. -/
noncomputable def farWave (ħ m : ℝ) (φ : V → ℂ) (x : V) (t : ℝ) : ℂ :=
  spreadFactor V ħ m t * (chirp (reach ħ m t) x * φ ((reach ħ m t)⁻¹ • x))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_sq_spreadFactor (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    ‖spreadFactor V ħ m t‖ ^ 2 = (reach ħ m t ^ Module.finrank ℝ V)⁻¹ := by
  have hL := reach_pos hħ hm ht
  have e1 : ‖(m / (2 * π * I * ħ * t) : ℂ)‖ = (reach ħ m t)⁻¹ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, norm_real,
      norm_real, Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hħ.le, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg Real.pi_pos.le, reach, Complex.norm_ofNat, mul_one, inv_div]
  have e2 : (Module.finrank ℝ V / 2 : ℂ) = ((Module.finrank ℝ V / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [spreadFactor, e2, norm_cpow_real, e1, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hL).le]
  push_cast
  rw [div_mul_cancel₀ _ (two_ne_zero), Real.rpow_natCast, inv_pow]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_sq_farWave (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) (φ : V → ℂ) (x : V) :
    ‖farWave ħ m φ x t‖ ^ 2 = (reach ħ m t ^ Module.finrank ℝ V)⁻¹ * ‖φ ((reach ħ m t)⁻¹ • x)‖ ^ 2 := by
  rw [farWave, norm_mul, norm_mul, norm_chirp, one_mul, mul_pow, norm_sq_spreadFactor hħ hm ht]

/-- The probability of the wave far away in a cone is that of the momenta in the cone. -/
lemma setIntegral_norm_sq_farWave (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) (φ : V → ℂ) {C : Set V}
    (hC : MeasurableSet C) (hcone : ∀ x : V, ∀ r : ℝ, 0 < r → (r • x ∈ C ↔ x ∈ C)) :
    ∫ x in C, ‖farWave ħ m φ x t‖ ^ 2 = ∫ w in C, ‖φ w‖ ^ 2 := by
  have hL := reach_pos hħ hm ht
  rw [← integral_indicator hC, ← integral_indicator hC]
  have e : ∀ x, C.indicator (fun x => ‖farWave ħ m φ x t‖ ^ 2) x = (reach ħ m t ^ Module.finrank ℝ V)⁻¹ *
      (fun w => C.indicator (fun w => ‖φ w‖ ^ 2) w) ((reach ħ m t)⁻¹ • x) := fun x => by
    have h1 := hcone x (reach ħ m t)⁻¹ (inv_pos.2 hL)
    by_cases hx : x ∈ C
    · simp only [indicator_of_mem hx, indicator_of_mem (h1.2 hx), norm_sq_farWave hħ hm ht]
    · simp only [indicator_of_notMem hx, indicator_of_notMem fun h => hx (h1.1 h), mul_zero]
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hL.le, smul_eq_mul, inv_mul_cancel_left₀]
  exact (pow_pos hL _).ne'

lemma integral_norm_sq_farWave (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) (φ : V → ℂ) :
    ∫ x, ‖farWave ħ m φ x t‖ ^ 2 = ∫ w, ‖φ w‖ ^ 2 := by
  have := setIntegral_norm_sq_farWave hħ hm ht φ MeasurableSet.univ (fun _ _ _ => by simp)
  simpa using this

/-- A square integrable function stays one when its argument is magnified. -/
lemma memLp_comp_smul {f : V → ℂ} (h2 : MemLp f 2) {a : ℝ} (ha0 : a ≠ 0) : MemLp (fun x => f (a • x)) 2 := by
  have hs : AEStronglyMeasurable (fun x : V => f (a • x)) volume := by
    have h3 : AEStronglyMeasurable f (Measure.map (fun x : V => a • x) volume) := by
      rw [Measure.map_addHaar_smul _ ha0]
      exact h2.aestronglyMeasurable.smul_measure _
    exact h3.comp_measurable (measurable_const_smul a)
  have hsq : Integrable fun w => ‖f w‖ ^ 2 := by simpa using h2.integrable_norm_pow two_ne_zero
  exact (memLp_two_iff_integrable_sq_norm hs).2 ((integrable_comp_smul_iff volume (fun w => ‖f w‖ ^ 2) ha0).2 hsq)

lemma memLp_farWave (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {φ : V → ℂ} (h2 : MemLp φ 2) :
    MemLp (fun x => farWave ħ m φ x t) 2 :=
  (memLp_chirp (memLp_comp_smul h2 (inv_ne_zero (reach_pos hħ hm ht).ne')) (reach ħ m t)).const_mul _

/-- The wave at the time `t` is the far one of `𝓕(chirp L · ψ₀)`, exactly. -/
lemma wave_eq_farWave (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {ψ₀ : V → ℂ} (h1 : Integrable ψ₀)
    (hF : Integrable (𝓕 ψ₀)) (x : V) : wave ħ m (0 : V) (𝓕 ψ₀) x t =
      farWave ħ m (𝓕 fun y => chirp (reach ħ m t) y * ψ₀ y) x t := by
  have hL := reach_pos hħ hm ht
  rw [wave_eq_fresnel hħ hm ht h1 hF, farWave, spreadFactor]
  refine congrArg (fun z : ℂ => (m / (2 * π * I * ħ * t) : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) * z) ?_
  rw [Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, chirp]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have e3 : m * ‖x - y‖ ^ 2 / (2 * ħ * t) = π * ‖x‖ ^ 2 / reach ħ m t +
      -2 * π * inner ℝ y ((reach ħ m t)⁻¹ • x) + π * ‖y‖ ^ 2 / reach ħ m t := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, reach]
    have := Real.pi_pos
    field_simp
    ring
  rw [e3]; push_cast; ring

/-- The square of a sum in the mean. -/
lemma integral_norm_sq_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x + g x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ + 2 * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have i1 := hf.integrable_norm_pow two_ne_zero
  have i2 := hg.integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono ((hf.add hg).integrable_norm_pow two_ne_zero) ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
  have h7 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

/-- If two families of waves disappear in the mean square, so does their sum. -/
lemma tendsto_sq_add {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {T : Filter ι} {f g : ι → α → ℂ}
    (hf : ∀ᶠ t in T, MemLp (f t) 2 μ) (hg : ∀ᶠ t in T, MemLp (g t) 2 μ)
    (h1 : Tendsto (fun t => ∫ x, ‖f t x‖ ^ 2 ∂μ) T (𝓝 0)) (h2 : Tendsto (fun t => ∫ x, ‖g t x‖ ^ 2 ∂μ) T (𝓝 0)) :
    Tendsto (fun t => ∫ x, ‖f t x + g t x‖ ^ 2 ∂μ) T (𝓝 0) := by
  have h3 := (h1.const_mul 2).add (h2.const_mul 2)
  simp only [mul_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _) ?_
  filter_upwards [hf, hg] with t a b using integral_norm_sq_add_le a b

lemma memLp_wave {φ : V → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2) (t : ℝ) :
    MemLp (fun x => wave ħ m (0 : V) φ x t) 2 := by
  have hc : Continuous fun x => wave ħ m (0 : V) φ x t := by
    refine continuous_of_dominated (bound := fun w => ‖φ w‖) (fun x => ?_) (fun x => ae_of_all _ fun w => ?_)
      h1.norm (ae_of_all _ fun w => ?_)
    · exact (by unfold phase; fun_prop : Continuous fun w => cexp (I * phase ħ m 0 x t w)).aestronglyMeasurable.mul
        h1.aestronglyMeasurable
    · rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
    · unfold phase; fun_prop
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 (integral_norm_sq_wave_spectrum h1 h2 t).1

private lemma tendsto_chirp_one (hħ : 0 < ħ) (hm : 0 < m) {ψ₀ : V → ℂ} (h2 : MemLp ψ₀ 2) :
    Tendsto (fun t => ∫ y, ‖(chirp (reach ħ m t) y - 1) * ψ₀ y‖ ^ 2) atTop (𝓝 0) := by
  have hr : Tendsto (fun t => (reach ħ m t)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have hp : 0 < 2 * π * ħ / m := by have := Real.pi_pos; positivity
    exact (tendsto_id.const_mul_atTop hp).congr fun t => by simp only [reach, id_eq]; ring
  have hsq : Integrable fun y => ‖ψ₀ y‖ ^ 2 := by simpa using h2.integrable_norm_pow two_ne_zero
  have h0 : ∫ _y : V, (0 : ℝ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 4 * ‖ψ₀ y‖ ^ 2) ?_ ?_
    (hsq.const_mul 4) ?_
  · exact Eventually.of_forall fun t => (((continuous_chirp _).sub
      continuous_const).aestronglyMeasurable.mul h2.aestronglyMeasurable).norm.pow 2
  · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have h3 : ‖chirp (reach ħ m t) y - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_chirp, norm_one]; norm_num
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖ψ₀ y‖)]
  · refine Eventually.of_forall fun y => ?_
    have hc : Continuous fun r : ℝ => ‖(cexp (I * (π * ‖y‖ ^ 2 * r : ℝ)) - 1) * ψ₀ y‖ ^ 2 := by
      fun_prop
    have h5 := (hc.tendsto 0).comp hr
    have e5 : ‖(cexp (I * (π * ‖y‖ ^ 2 * 0 : ℝ)) - 1) * ψ₀ y‖ ^ 2 = 0 := by simp
    rw [e5] at h5
    exact h5.congr fun t => by simp only [Function.comp, chirp, div_eq_mul_inv]

/-- For a source that is itself integrable. -/
private lemma tendsto_farWave_source (hħ : 0 < ħ) (hm : 0 < m) {ψ₀ : V → ℂ} (h1 : Integrable ψ₀)
    (h2 : MemLp ψ₀ 2) (hF : Integrable (𝓕 ψ₀)) :
    Tendsto (fun t => ∫ x, ‖wave ħ m (0 : V) (𝓕 ψ₀) x t - farWave ħ m (𝓕 ψ₀) x t‖ ^ 2) atTop (𝓝 0) := by
  refine (tendsto_chirp_one hħ hm h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have c1 := integrable_chirp h1 (reach ħ m t)
  have c2 := memLp_chirp h2 (reach ħ m t)
  have d1 : Integrable fun y => (chirp (reach ħ m t) y - 1) * ψ₀ y :=
    (c1.sub h1).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have d2 : MemLp (fun y => (chirp (reach ħ m t) y - 1) * ψ₀ y) 2 :=
    (c2.sub h2).ae_eq (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have e2 : ∀ w, 𝓕 (fun y => chirp (reach ħ m t) y * ψ₀ y) w - 𝓕 ψ₀ w =
      𝓕 (fun y => (chirp (reach ħ m t) y - 1) * ψ₀ y) w := fun w => by
    have hc : Continuous fun y : V => cexp ((↑(-2 * π * ⟪y, w⟫) * I)) := by fun_prop
    have hb : ∀ᵐ y : V, ‖cexp ((↑(-2 * π * ⟪y, w⟫) * I))‖ ≤ 1 :=
      Eventually.of_forall fun y => (norm_exp_ofReal_mul_I _).le
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    simp only [smul_eq_mul]
    rw [← integral_sub (c1.bdd_mul hc.aestronglyMeasurable hb) (h1.bdd_mul hc.aestronglyMeasurable hb)]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have e3 : ∀ x, wave ħ m (0 : V) (𝓕 ψ₀) x t - farWave ħ m (𝓕 ψ₀) x t =
      farWave ħ m (𝓕 fun y => (chirp (reach ħ m t) y - 1) * ψ₀ y) x t := fun x => by
    rw [wave_eq_farWave hħ hm ht h1 hF, farWave, farWave, farWave, ← e2]; ring
  simp only [e3]
  rw [integral_norm_sq_farWave hħ hm ht, integral_norm_sq_fourier d1 d2]

/-- **The wave after a long flight**, with its phase, for any spectrum: `∫ |Ψ - Ψ_far|² → 0`. -/
theorem tendsto_farWave (hħ : 0 < ħ) (hm : 0 < m) {φ : V → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2) :
    Tendsto (fun t => ∫ x, ‖wave ħ m (0 : V) φ x t - farWave ħ m φ x t‖ ^ 2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * δ ^ 2 < ε / 2 := by
    have h3 : Tendsto (fun δ : ℝ => 8 * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Continuous fun δ : ℝ => 8 * δ ^ 2 := by fun_prop
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h5, h6⟩ := ((h3.eventually_lt_const (half_pos hε)).and self_mem_nhdsWithin).exists
    exact ⟨δ, h6, h5⟩
  -- a smooth spectrum close to this one
  obtain ⟨χ, hχ⟩ := (SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) (μ := volume)
    (p := 2) (by simp)).exists_dist_lt (h2.toLp φ) hδ0
  have k1 : Integrable χ := χ.integrable
  have k2 : MemLp χ 2 := χ.memLp 2
  have hd : ∫ w, ‖φ w - χ w‖ ^ 2 ≤ δ ^ 2 := by
    have h3 := integral_norm_sq_Lp (h2.toLp φ - k2.toLp χ)
    have h4 : ‖h2.toLp φ - k2.toLp χ‖ ≤ δ := by rw [← dist_eq_norm]; exact hχ.le
    have h5 : ∫ w, ‖φ w - χ w‖ ^ 2 = ∫ w, ‖(h2.toLp φ - k2.toLp χ) w‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (h2.toLp φ) (k2.toLp χ), h2.coeFn_toLp, k2.coeFn_toLp] with w a b c
      rw [a, Pi.sub_apply, b, c]
    rw [h5, h3]
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have i1 : Integrable fun w => φ w - χ w := h1.sub k1
  have i2 : MemLp (fun w => φ w - χ w) 2 := h2.sub k2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : SchwartzMap V ℂ, 𝓕 (ψ : V → ℂ) = χ :=
    ⟨𝓕⁻ χ, by rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]⟩
  have hs := tendsto_farWave_source hħ hm (ψ₀ := ψ) ψ.integrable (ψ.memLp 2) (by rw [hψ]; exact k1)
  rw [hψ] at hs
  filter_upwards [hs.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith), eventually_gt_atTop 0] with t h3 ht
  have m1 := memLp_wave (ħ := ħ) (m := m) i1 i2 t
  have m2 := memLp_farWave hħ hm ht i2
  have m3 := (memLp_wave (ħ := ħ) (m := m) k1 k2 t).sub (memLp_farWave hħ hm ht k2)
  have hi : ∀ {f : V → ℂ}, Integrable f → ∀ x, Integrable fun w => cexp (I * phase ħ m 0 x t w) * f w :=
    fun {f} hf x => hf.bdd_mul (by unfold phase; fun_prop) (ae_of_all _ fun w => by
      rw [mul_comm]; exact (norm_exp_ofReal_mul_I _).le) (c := 1)
  have ew : ∀ x, wave ħ m (0 : V) (fun w => φ w - χ w) x t = wave ħ m 0 φ x t - wave ħ m 0 χ x t := fun x => by
    rw [wave, wave, wave, ← integral_sub (hi h1 x) (hi k1 x)]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have e : ∀ x, wave ħ m (0 : V) φ x t - farWave ħ m φ x t =
      (wave ħ m (0 : V) (fun w => φ w - χ w) x t - farWave ħ m (fun w => φ w - χ w) x t) +
        (wave ħ m (0 : V) χ x t - farWave ħ m χ x t) := fun x => by
    rw [ew, farWave, farWave, farWave]; ring
  have b1 := integral_norm_sq_add_le (m1.sub m2) m3
  have b2 := integral_norm_sq_add_le m1 m2.neg
  simp only [Pi.sub_apply, Pi.neg_apply, ← sub_eq_add_neg, norm_neg] at b1 b2
  rw [(integral_norm_sq_wave_spectrum i1 i2 t).2, integral_norm_sq_farWave hħ hm ht] at b2
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  simp only [e]
  linarith

end PhyslibColdAtoms.TimeOfFlight
