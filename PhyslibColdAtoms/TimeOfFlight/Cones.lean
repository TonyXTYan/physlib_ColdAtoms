/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.TimeOfFlight.FarField

/-!
# After a long flight there are no atoms where no momentum points

## Overview

A free wave whose spectrum vanishes in a cone of directions leaves this cone: the probability to find
the atom there tends to zero. The far field gives this for a smooth spectrum, and the conservation of
probability carries it over to any spectrum.

## Key results

* `integral_norm_sq_wave_spectrum` : the probability is `∫ |φ|²` at every time, for any spectrum.
* `tendsto_wave_cone` : **an empty direction stays empty**.

## Hypotheses

No interactions during the flight and no gravity. The spectrum is integrable and square integrable.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Complex FourierTransform Set
open scoped Real RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A phase that is quadratic in the wave number. -/
private lemma quadratic_phase (a : ℝ) : ∃ E : V → ℂ, (∀ w, E w = cexp (I * (-(a * ‖w‖ ^ 2) : ℝ))) ∧
    Continuous E ∧ ∀ w, ‖E w‖ = 1 :=
  ⟨fun w => cexp (I * (-(a * ‖w‖ ^ 2) : ℝ)), fun _ => rfl, by fun_prop, fun w => by
    dsimp only; rw [mul_comm]; exact norm_exp_ofReal_mul_I _⟩

/-- The probability at any time from the spectrum alone. -/
theorem integral_norm_sq_wave_spectrum {φ : V → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2) (t : ℝ) :
    Integrable (fun x => ‖wave ħ m (0 : V) φ x t‖ ^ 2) ∧
      ∫ x, ‖wave ħ m (0 : V) φ x t‖ ^ 2 = ∫ w, ‖φ w‖ ^ 2 := by
  obtain ⟨E, hE, cE, nE⟩ := quadratic_phase (V := V) (2 * π ^ 2 * ħ / m * t)
  have g1 : Integrable fun w => E w * φ w :=
    h1.bdd_mul cE.aestronglyMeasurable (ae_of_all _ fun w => (nE w).le)
  have g2 : MemLp (fun w => E w * φ w) 2 :=
    h2.of_le (cE.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (ae_of_all _ fun w => by rw [norm_mul, nE, one_mul])
  have e : ∀ x, wave ħ m (0 : V) φ x t = 𝓕 (fun w => E w * φ w) (-x) := fun x => by
    rw [Real.fourier_eq', wave]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [phase, inner_zero_left, inner_zero_right, norm_zero, inner_neg_right, smul_eq_mul]
    rw [← mul_assoc, hE, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [e]
  refine ⟨((memLp_fourier g1 g2).integrable_norm_pow two_ne_zero).comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun x => ‖𝓕 (fun w => E w * φ w) x‖ ^ 2), integral_norm_sq_fourier g1 g2]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [norm_mul, nE, one_mul])

private lemma wave_sub {φ χ : V → ℂ} (h1 : Integrable φ) (h2 : Integrable χ) (x : V) (t : ℝ) :
    wave ħ m (0 : V) (fun w => φ w - χ w) x t = wave ħ m 0 φ x t - wave ħ m 0 χ x t := by
  have hi : ∀ {f : V → ℂ}, Integrable f → Integrable fun w => cexp (I * phase ħ m 0 x t w) * f w :=
    fun {f} hf => hf.bdd_mul (by unfold phase; fun_prop) (ae_of_all _ fun w => by
      rw [mul_comm]; exact (norm_exp_ofReal_mul_I _).le) (c := 1)
  rw [wave, wave, wave, ← integral_sub (hi h1) (hi h2)]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- The far field in a cone holds the spectrum in the cone. -/
private lemma integral_farField_cone (hħ : 0 < ħ) (hm : 0 < m) {C : Set V} (hC : MeasurableSet C)
    (hcone : ∀ x : V, ∀ r : ℝ, 0 < r → (r • x ∈ C ↔ x ∈ C)) (ψ₀ : V → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ x in C, farField ħ m 0 ψ₀ x t = ∫ w in C, ‖𝓕 ψ₀ w‖ ^ 2 := by
  have hL := reach_pos hħ hm ht
  rw [← integral_indicator hC, ← integral_indicator hC]
  have e : ∀ x, C.indicator (fun x => farField ħ m 0 ψ₀ x t) x = (reach ħ m t ^ Module.finrank ℝ V)⁻¹ *
      (fun w => C.indicator (fun w => ‖𝓕 ψ₀ w‖ ^ 2) w) ((reach ħ m t)⁻¹ • x) := fun x => by
    have h1 := hcone x (reach ħ m t)⁻¹ (inv_pos.2 hL)
    by_cases hx : x ∈ C
    · simp only [indicator_of_mem hx, indicator_of_mem (h1.2 hx), farField, smul_zero, sub_zero]
    · simp only [indicator_of_notMem hx, indicator_of_notMem fun h => hx (h1.1 h), mul_zero]
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hL.le, smul_eq_mul, inv_mul_cancel_left₀]
  exact (pow_pos hL _).ne'

/-- **An empty direction stays empty**: if no momentum of a free wave points into a cone, the
probability to find the atom there tends to zero. -/
theorem tendsto_wave_cone (hħ : 0 < ħ) (hm : 0 < m) {φ : V → ℂ} (h1 : Integrable φ) (h2 : MemLp φ 2)
    {C : Set V} (hC : MeasurableSet C) (hcone : ∀ x : V, ∀ r : ℝ, 0 < r → (r • x ∈ C ↔ x ∈ C))
    (h0 : ∀ w ∈ C, φ w = 0) :
    Tendsto (fun t => ∫ x in C, ‖wave ħ m (0 : V) φ x t‖ ^ 2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ^ 2 < ε / 2 := by
    have h3 : Tendsto (fun δ : ℝ => 4 * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Continuous fun δ : ℝ => 4 * δ ^ 2 := by fun_prop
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
  -- the smooth one
  obtain ⟨ψ, hψ⟩ : ∃ ψ : SchwartzMap V ℂ, 𝓕 (ψ : V → ℂ) = χ :=
    ⟨𝓕⁻ χ, by rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]⟩
  have hfar := tendsto_far_field hħ hm (0 : V) (ψ₀ := ψ) ψ.integrable (ψ.memLp 2) (by rw [hψ]; exact k1)
  rw [hψ] at hfar
  have hsC : ∫ w in C, ‖χ w‖ ^ 2 ≤ δ ^ 2 := by
    have h3 : ∫ w in C, ‖χ w‖ ^ 2 = ∫ w in C, ‖φ w - χ w‖ ^ 2 := setIntegral_congr_fun hC fun w hw => by
      rw [h0 w hw, zero_sub, norm_neg]
    rw [h3]
    exact (setIntegral_le_integral (i2.integrable_norm_pow two_ne_zero) (ae_of_all _ fun w => sq_nonneg _)).trans hd
  filter_upwards [hfar.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith), eventually_gt_atTop 0] with t h3 ht
  obtain ⟨p1, q1⟩ := integral_norm_sq_wave_spectrum (ħ := ħ) (m := m) i1 i2 t
  obtain ⟨p2, -⟩ := integral_norm_sq_wave_spectrum (ħ := ħ) (m := m) k1 k2 t
  obtain ⟨p3, -⟩ := integral_norm_sq_wave_spectrum (ħ := ħ) (m := m) h1 h2 t
  have hff : Integrable fun x => farField ħ m 0 ψ x t := by
    have hL := (reach_pos hħ hm ht).ne'
    have h4 : Integrable fun w => ‖𝓕 (ψ : V → ℂ) w‖ ^ 2 := by
      rw [hψ]; exact k2.integrable_norm_pow two_ne_zero
    refine (((integrable_comp_smul_iff volume (fun w => ‖𝓕 (ψ : V → ℂ) w‖ ^ 2) (inv_ne_zero hL)).2 h4).const_mul
      (reach ħ m t ^ Module.finrank ℝ V)⁻¹).congr (ae_of_all _ fun x => ?_)
    simp only [farField, smul_zero, sub_zero]
  have b1 : ∫ x in C, ‖wave ħ m (0 : V) χ x t‖ ^ 2 ≤ ε / 4 + δ ^ 2 := by
    have h5 : ∫ x in C, (‖wave ħ m (0 : V) χ x t‖ ^ 2 - farField ħ m 0 ψ x t) ≤ ε / 4 := by
      refine le_trans ?_ h3.le
      refine (setIntegral_mono (p2.sub hff).integrableOn (p2.sub hff).abs.integrableOn fun x => le_abs_self _).trans ?_
      exact setIntegral_le_integral (p2.sub hff).abs (ae_of_all _ fun x => abs_nonneg _)
    rw [integral_sub p2.integrableOn hff.integrableOn, integral_farField_cone hħ hm hC hcone ψ ht, hψ] at h5
    linarith
  have b2 : ∫ x in C, ‖wave ħ m (0 : V) φ x t‖ ^ 2 ≤ ∫ x in C,
      (2 * ‖wave ħ m (0 : V) (fun w => φ w - χ w) x t‖ ^ 2 + 2 * ‖wave ħ m (0 : V) χ x t‖ ^ 2) := by
    refine setIntegral_mono p3.integrableOn ((p1.const_mul 2).add (p2.const_mul 2)).integrableOn fun x => ?_
    have h6 := wave_sub (ħ := ħ) (m := m) h1 k1 x t
    have h7 := norm_add_le (wave ħ m (0 : V) (fun w => φ w - χ w) x t) (wave ħ m (0 : V) χ x t)
    have h8 : wave ħ m (0 : V) (fun w => φ w - χ w) x t + wave ħ m (0 : V) χ x t = wave ħ m (0 : V) φ x t := by
      rw [h6]; ring
    rw [h8] at h7
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h7 2, sq_nonneg
      (‖wave ħ m (0 : V) (fun w => φ w - χ w) x t‖ - ‖wave ħ m (0 : V) χ x t‖)]
  rw [integral_add (p1.const_mul 2).integrableOn (p2.const_mul 2).integrableOn, integral_const_mul,
    integral_const_mul] at b2
  have b3 := (setIntegral_le_integral (s := C) p1 (ae_of_all _ fun x => sq_nonneg _)).trans (q1.le.trans hd)
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  linarith

end PhyslibColdAtoms.TimeOfFlight
