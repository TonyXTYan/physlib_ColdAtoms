/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Feedback cooling of one oscillator with a noisy detector

## Overview

A mode with the frequency `ω₀` is watched, and a force proportional to its measured velocity damps
it: `x'' + 2Γx' + ω₀²x = f`, where the amplitude decays at the rate `Γ`. Two white noises drive it.

* The detector shows `x + ζ`, so the loop feeds `-2Γζ'` back into the motion.
* A random force, for example the back-action of the measurement or a warm bath, adds `F/M`.

The mean square of a stationary variable is the integral of its spectrum, `⟨x²⟩ = ∫ S_x(ω) dω/2π`.
For white noises with the two-sided spectral densities `S_ζ` and `S_F` this file does the integrals:

  `⟨x²⟩ = Γ S_ζ + S_F/(4Γω₀²M²)`.

Stronger damping removes more of the random force and paints more of the detector's noise onto the
mode. The best compromise costs `ω₀√(S_ζ S_F)`, and since a detector and its back-action obey
`S_ζ S_F ≥ ħ²/4`, the loop cannot take `M ω₀²⟨x²⟩` below `ħω₀/2`, the value of the ground state.

## Key results

* `integral_response`, `integral_sq_mul_response` : `∫ dω/((ω²-ω₀²)² + 4Γ²ω²) = π/(2Γω₀²)` and
  `∫ ω²dω/((ω²-ω₀²)² + 4Γ²ω²) = π/(2Γ)`, for weak, critical and strong damping alike.
* `variance_eq` : the formula above.
* `two_mul_sqrt_le_energy`, `ground_state_le` : the bound.
* `energy_at_best_gain` : it is reached.

## What is assumed

The stationary mean square is the integral over the spectrum, which is the definition `variance` here;
the noises are white and independent; the loop has no delay and no limit to its bandwidth. For such an
ideal loop `⟨x'²⟩` diverges, so the statements are about `⟨x²⟩` alone.

## References

* S. Mancini, D. Vitali, P. Tombesi, *Optomechanical cooling of a macroscopic oscillator by homodyne
  feedback*, Phys. Rev. Lett. 80, 688 (1998).
* M. Poggio, C. L. Degen, H. J. Mamin, D. Rugar, *Feedback cooling of a cantilever's fundamental mode
  below 5 mK*, Phys. Rev. Lett. 99, 017201 (2007).
* J.-M. Courty, A. Heidmann, M. Pinard, *Quantum limits of cold damping with optomechanical coupling*,
  Eur. Phys. J. D 17, 399 (2001).
-/

namespace PhyslibColdAtoms.ColdDamping

open MeasureTheory Set Filter Topology Real

variable {Γ ω₀ ω : ℝ}

/-- `|ω₀² - ω² - 2iΓω|⁻²`: the response of the damped mode to a force of frequency `ω`. -/
noncomputable def response (Γ ω₀ ω : ℝ) : ℝ := ((ω ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * ω ^ 2)⁻¹

theorem denominator_pos (hΓ : 0 < Γ) (h0 : 0 < ω₀) (ω : ℝ) :
    0 < (ω ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * ω ^ 2 := by
  rcases eq_or_ne ω 0 with rfl | h
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two,
      Even.neg_pow, mul_zero, add_zero]
    positivity
  · positivity

theorem response_pos (hΓ : 0 < Γ) (h0 : 0 < ω₀) (ω : ℝ) : 0 < response Γ ω₀ ω :=
  inv_pos.2 (denominator_pos hΓ h0 ω)

theorem continuous_response (hΓ : 0 < Γ) (h0 : 0 < ω₀) : Continuous (response Γ ω₀) := by
  unfold response
  exact Continuous.inv₀ ((((continuous_pow 2).sub continuous_const).pow 2).add
    (continuous_const.mul (continuous_pow 2))) fun ω => (denominator_pos hΓ h0 ω).ne'

/-- The antiderivative of `(ω² + ω₀²) response`. -/
theorem hasDerivAt_arctan (hΓ : 0 < Γ) (h0 : 0 < ω₀) (hω : 0 < ω) :
    HasDerivAt (fun ω => arctan ((ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) / (2 * Γ))
      ((ω ^ 2 + ω₀ ^ 2) * response Γ ω₀ ω) ω := by
  have h1 := ((((hasDerivAt_id ω).sub ((hasDerivAt_inv hω.ne').const_mul (ω₀ ^ 2))).div_const
    (2 * Γ)).arctan).div_const (2 * Γ)
  refine h1.congr_deriv ?_
  have h2 := (denominator_pos hΓ h0 ω).ne'
  have h3 : 1 + ((ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) ^ 2 =
      ((ω ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * ω ^ 2) / (4 * Γ ^ 2 * ω ^ 2) := by
    field_simp
    ring
  have h4 : ((id : ℝ → ℝ) - (fun y : ℝ => ω₀ ^ 2 * y⁻¹) : ℝ → ℝ) ω = ω - ω₀ ^ 2 * ω⁻¹ := rfl
  rw [h4, h3, response]
  field_simp
  ring

theorem tendsto_arg_atTop (hΓ : 0 < Γ) :
    Tendsto (fun ω => (ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) atTop atTop := by
  have h1 : Tendsto (fun ω : ℝ => ω₀ ^ 2 * ω⁻¹) atTop (𝓝 (ω₀ ^ 2 * 0)) :=
    tendsto_inv_atTop_zero.const_mul _
  exact (tendsto_id.atTop_add h1.neg |>.congr fun x => by simp [sub_eq_add_neg]).atTop_div_const
    (by positivity)

theorem tendsto_arg_zero (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    Tendsto (fun ω => (ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun ω : ℝ => ω₀ ^ 2 * ω⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have h2 : Tendsto (fun ω : ℝ => ω) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (h2.add_atBot (tendsto_neg_atTop_atBot.comp h1) |>.congr fun x => by
    simp [sub_eq_add_neg]).atBot_div_const (by positivity)

/-- The part of the integral that has an elementary antiderivative. -/
theorem integrableOn_sum (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    IntegrableOn (fun ω => (ω ^ 2 + ω₀ ^ 2) * response Γ ω₀ ω) (Ioi 0) ∧
      ∫ ω in Ioi (0 : ℝ), (ω ^ 2 + ω₀ ^ 2) * response Γ ω₀ ω = π / (2 * Γ) := by
  set F : ℝ → ℝ := fun ω => arctan ((ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) / (2 * Γ) with hF
  have l1 : Tendsto F atTop (𝓝 (π / 2 / (2 * Γ))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp (tendsto_arg_atTop hΓ)).div_const _
  have l0 : Tendsto F (𝓝[>] 0) (𝓝 (-(π / 2) / (2 * Γ))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp (tendsto_arg_zero hΓ h0)).div_const _
  set G := Function.update F 0 (-(π / 2) / (2 * Γ)) with hG
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G ((x ^ 2 + ω₀ ^ 2) * response Γ ω₀ x) x := fun x hx =>
    (hasDerivAt_arctan hΓ h0 hx).congr_of_eventuallyEq <| by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < x from hx)] with y hy
      rw [hG, Function.update_of_ne (ne_of_gt hy)]
  have hc : ContinuousWithinAt G (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, hG]
    simpa [ContinuousWithinAt] using continuousWithinAt_update_same.2 (l0.mono_left (by simp))
  have hp : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (x ^ 2 + ω₀ ^ 2) * response Γ ω₀ x := fun x _ =>
    mul_nonneg (by positivity) (response_pos hΓ h0 x).le
  have hl : Tendsto G atTop (𝓝 (π / 2 / (2 * Γ))) := l1.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hG, Function.update_of_ne (ne_of_gt hy)]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl, hG, Function.update_self]
  field_simp
  ring

theorem integrableOn_response (hΓ : 0 < Γ) (h0 : 0 < ω₀) : IntegrableOn (response Γ ω₀) (Ioi 0) := by
  refine ((integrableOn_sum hΓ h0).1.const_mul (ω₀ ^ 2)⁻¹).mono'
    (continuous_response hΓ h0).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have h := response_pos hΓ h0 ω
  rw [norm_eq_abs, abs_of_pos h, ← mul_assoc]
  refine le_mul_of_one_le_left h.le ?_
  rw [inv_mul_eq_div, one_le_div (by positivity)]
  nlinarith [sq_nonneg ω]

theorem integrableOn_sq_mul_response (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    IntegrableOn (fun ω => ω ^ 2 * response Γ ω₀ ω) (Ioi 0) :=
  ((integrableOn_sum hΓ h0).1.sub ((integrableOn_response hΓ h0).const_mul (ω₀ ^ 2))).congr
    (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)

/-- The frequencies `ω` and `ω₀²/ω` exchange the two integrals. -/
theorem integral_swap (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    ∫ ω in Ioi (0 : ℝ), ω₀ ^ 2 * response Γ ω₀ ω = ∫ ω in Ioi (0 : ℝ), ω ^ 2 * response Γ ω₀ ω := by
  have h1 := integral_comp_rpow_Ioi (fun y : ℝ => ω₀ ^ 2 * ((ω₀ ^ 2 * y) ^ 2 * response Γ ω₀ (ω₀ ^ 2 * y)))
    (p := -1) (by norm_num)
  have h2 := integral_comp_mul_left_Ioi (fun y : ℝ => y ^ 2 * response Γ ω₀ y) 0
    (b := ω₀ ^ 2) (by positivity)
  rw [mul_zero, smul_eq_mul] at h2
  rw [integral_const_mul (ω₀ ^ 2) (fun y : ℝ => (ω₀ ^ 2 * y) ^ 2 * response Γ ω₀ (ω₀ ^ 2 * y)), h2,
    mul_inv_cancel_left₀ (by positivity)] at h1
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  have e1 : x ^ (-1 - 1 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg hx'.le, rpow_natCast]
  have e2 : x ^ (-1 : ℝ) = x⁻¹ := rpow_neg_one x
  have d1 := (denominator_pos hΓ h0 x).ne'
  have d2 := (denominator_pos hΓ h0 (ω₀ ^ 2 * x⁻¹)).ne'
  simp only [e1, e2, abs_neg, abs_one, one_mul, smul_eq_mul, response]
  have e3 : ((ω₀ ^ 2 * x⁻¹) ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * (ω₀ ^ 2 * x⁻¹) ^ 2 =
      ω₀ ^ 4 * ((x ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * x ^ 2) / x ^ 4 := by
    field_simp
    ring
  rw [e3]
  field_simp

theorem integral_Ioi (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    ∫ ω in Ioi (0 : ℝ), ω ^ 2 * response Γ ω₀ ω = π / (4 * Γ) := by
  have h1 := (integrableOn_sum hΓ h0).2
  simp only [add_mul] at h1
  rw [integral_add (integrableOn_sq_mul_response hΓ h0)
    ((integrableOn_response hΓ h0).const_mul _), integral_swap hΓ h0] at h1
  rw [show π / (4 * Γ) = π / (2 * Γ) / 2 by field_simp; ring]
  linarith

/-- **`∫ ω²dω/((ω² - ω₀²)² + 4Γ²ω²) = π/(2Γ)`**, whatever the frequency of the mode. -/
theorem integral_sq_mul_response (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    ∫ ω, ω ^ 2 * response Γ ω₀ ω = π / (2 * Γ) := by
  have h1 := integral_comp_abs (f := fun ω => ω ^ 2 * response Γ ω₀ ω)
  simp only [response, sq_abs] at h1
  have h2 := integral_Ioi hΓ h0
  simp only [response] at h2 ⊢
  rw [h1, h2]
  field_simp
  ring

/-- **`∫ dω/((ω² - ω₀²)² + 4Γ²ω²) = π/(2Γω₀²)`.** -/
theorem integral_response (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
    ∫ ω, response Γ ω₀ ω = π / (2 * Γ * ω₀ ^ 2) := by
  have h1 := integral_comp_abs (f := fun ω => response Γ ω₀ ω)
  have h2 := integral_swap hΓ h0
  rw [integral_Ioi hΓ h0, integral_const_mul] at h2
  simp only [response, sq_abs] at h1 h2 ⊢
  rw [h1, eq_div_iff (by positivity)]
  have h3 : π / (4 * Γ) * (4 * Γ) = π := by field_simp
  linear_combination 4 * Γ * h2 + h3

/-- The measured velocity fed back: mean square of `x` for a spectral density `Sζ` of the detector's
noise and `SF` of the random force, with the mass `M`; `S_x(ω) = (4Γ²ω² Sζ + SF/M²) response`. -/
noncomputable def variance (M Γ ω₀ Sζ SF : ℝ) : ℝ :=
  (∫ ω, (4 * Γ ^ 2 * ω ^ 2 * Sζ + SF / M ^ 2) * response Γ ω₀ ω) / (2 * π)

variable {M Sζ SF ħ : ℝ}

/-- **Mean square of the mode: detector noise that the loop paints on, plus what is left of the
random force.** -/
theorem variance_eq (hΓ : 0 < Γ) (h0 : 0 < ω₀) (M Sζ SF : ℝ) :
    variance M Γ ω₀ Sζ SF = Γ * Sζ + SF / (4 * Γ * ω₀ ^ 2 * M ^ 2) := by
  have i1 : Integrable (response Γ ω₀) := by
    by_contra h
    have := integral_response hΓ h0
    rw [integral_undef h] at this
    have h2 : 0 < π / (2 * Γ * ω₀ ^ 2) := by positivity
    linarith
  have i2 : Integrable fun ω => ω ^ 2 * response Γ ω₀ ω := by
    by_contra h
    have := integral_sq_mul_response hΓ h0
    rw [integral_undef h] at this
    have h2 : 0 < π / (2 * Γ) := by positivity
    linarith
  have e : ∀ ω, (4 * Γ ^ 2 * ω ^ 2 * Sζ + SF / M ^ 2) * response Γ ω₀ ω =
      4 * Γ ^ 2 * Sζ * (ω ^ 2 * response Γ ω₀ ω) + SF / M ^ 2 * response Γ ω₀ ω := fun ω => by ring
  simp only [variance, e]
  rw [integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_mul_response hΓ h0, integral_response hΓ h0]
  have := pi_pos.ne'
  rcases eq_or_ne M 0 with rfl | hM
  · field_simp
    ring
  · field_simp
    ring

/-- **No gain beats `ω₀√(Sζ SF)`.** -/
theorem two_mul_sqrt_le_energy (hΓ : 0 < Γ) (h0 : 0 < ω₀) (hM : 0 < M) (hζ : 0 ≤ Sζ) (hF : 0 ≤ SF) :
    ω₀ * √(Sζ * SF) ≤ M * ω₀ ^ 2 * variance M Γ ω₀ Sζ SF := by
  rw [variance_eq hΓ h0]
  have h1 : M * ω₀ ^ 2 * (Γ * Sζ + SF / (4 * Γ * ω₀ ^ 2 * M ^ 2)) =
      M * ω₀ ^ 2 * Γ * Sζ + SF / (4 * Γ * M) := by
    field_simp
  rw [h1, sqrt_mul hζ]
  have h2 := sq_nonneg (√(M * ω₀ ^ 2 * Γ) * √Sζ - √SF / √(4 * Γ * M))
  have h3 : √(M * ω₀ ^ 2 * Γ) = ω₀ * √(4 * Γ * M) / 2 := by
    rw [show M * ω₀ ^ 2 * Γ = (ω₀ / 2) ^ 2 * (4 * Γ * M) by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
    ring
  have h4 : 0 < √(4 * Γ * M) := sqrt_pos.2 (by positivity)
  have h5 : (√(M * ω₀ ^ 2 * Γ) * √Sζ - √SF / √(4 * Γ * M)) ^ 2 =
      M * ω₀ ^ 2 * Γ * Sζ + SF / (4 * Γ * M) -
        2 * (√(M * ω₀ ^ 2 * Γ) / √(4 * Γ * M)) * (√Sζ * √SF) := by
    rw [sub_sq, mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt hζ, sq_sqrt hF,
      sq_sqrt (by positivity)]
    ring
  rw [h5, h3] at h2
  rw [show ω₀ * √(4 * Γ * M) / 2 / √(4 * Γ * M) = ω₀ / 2 by field_simp] at h2
  linarith

/-- **The loop cannot cool below the ground state**: with `Sζ SF ≥ ħ²/4`, the least product that quantum
mechanics allows a detector and its back-action, `M ω₀²⟨x²⟩ ≥ ħω₀/2`. -/
theorem ground_state_le (hΓ : 0 < Γ) (h0 : 0 < ω₀) (hM : 0 < M) (hζ : 0 ≤ Sζ)
    (hF : 0 ≤ SF) (h : ħ ^ 2 / 4 ≤ Sζ * SF) :
    ħ * ω₀ / 2 ≤ M * ω₀ ^ 2 * variance M Γ ω₀ Sζ SF := by
  refine le_trans ?_ (two_mul_sqrt_le_energy hΓ h0 hM hζ hF)
  have h1 : ħ / 2 ≤ √(Sζ * SF) := le_sqrt_of_sq_le (by linarith [show (ħ / 2) ^ 2 = ħ ^ 2 / 4 by ring])
  nlinarith

/-- The bound is reached at the damping rate `Γ = √(SF/Sζ)/(2Mω₀)`. -/
theorem energy_at_best_gain (h0 : 0 < ω₀) (hM : 0 < M) (hζ : 0 < Sζ) (hF : 0 < SF) :
    M * ω₀ ^ 2 * variance M (√SF / √Sζ / (2 * M * ω₀)) ω₀ Sζ SF = ω₀ * √(Sζ * SF) := by
  have a := sqrt_pos.2 hζ
  have b := sqrt_pos.2 hF
  rw [variance_eq (by positivity) h0, sqrt_mul hζ.le]
  nth_rewrite 2 [← sq_sqrt hζ.le]
  nth_rewrite 2 [← sq_sqrt hF.le]
  field_simp
  ring

end PhyslibColdAtoms.ColdDamping
