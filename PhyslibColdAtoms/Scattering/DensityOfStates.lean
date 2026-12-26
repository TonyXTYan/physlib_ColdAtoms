/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.Bogoliubov
import PhyslibColdAtoms.Scattering.Coupling

/-!
# Density of relative states in three dimensions

## Overview

Fix the total momentum of two distinguishable atoms and a single internal channel.
The free relative motion has energy E = ħ²k²/(2μ), where μ is the reduced mass and k
is the length of the wave vector in radians per unit length. In a volume Ω the continuum
prescription counts Ω d³k/(2π)³ states. The angular integral gives 4π and the change
of variable from k to energy gives the density Ωμk/(2π²ħ²). It vanishes at threshold
and grows as the square root of the energy.

## Key results

* `integral_density` and `integrable_density_iff` take a function of energy between
  the three-dimensional wave vector integral and the energy integral.
* `density_kinetic` evaluates the density at a prescribed wave number.
* `states_below` counts the states inside a ball of radius k.

## Hypotheses

The mass and the volume are positive. The continuum measure is an input.
No limit of finite periodic boxes is taken here.
-/

namespace PhyslibColdAtoms.Scattering.RelativeStates

open Bogoliubov (kinetic)
open Constants MeasureTheory Real Set

noncomputable section

variable {μ Ω k E : ℝ}

/-- The inverse dispersion on positive energies, extended by zero below threshold. -/
def waveNumber (μ E : ℝ) : ℝ := √(2 * μ * E) / ℏ

/-- Density per unit energy for a single channel, counting all directions. -/
def density (μ Ω E : ℝ) : ℝ :=
  Ω * μ * waveNumber μ E / (2 * π ^ 2 * ℏ ^ 2)

/-- There are no states below threshold and the density vanishes at threshold. -/
theorem density_eq_zero (hμ : 0 < μ) (Ω : ℝ) (hE : E ≤ 0) : density μ Ω E = 0 := by
  have h : 2 * μ * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hE
  simp [density, waveNumber, sqrt_eq_zero_of_nonpos h]

/-- Every positive energy has a strictly positive density. -/
theorem density_pos (hμ : 0 < μ) (hΩ : 0 < Ω) (hE : 0 < E) : 0 < density μ Ω E := by
  have := ℏ_pos
  unfold density waveNumber
  positivity

/-- The zero extension is continuous, including at the threshold. -/
theorem continuous_density (μ Ω : ℝ) : Continuous (density μ Ω) := by
  unfold density waveNumber
  fun_prop

/-- The square-root law, including the zero extension on the negative axis. -/
theorem density_eq_sqrt (hμ : 0 < μ) (Ω E : ℝ) :
    density μ Ω E = density μ Ω 1 * √E := by
  unfold density waveNumber
  rw [mul_one, sqrt_mul (show 0 ≤ 2 * μ by positivity)]
  ring

/-- The energy determines the length of the wave vector. -/
theorem waveNumber_kinetic (hμ : 0 < μ) (hk : 0 ≤ k) : waveNumber μ (kinetic μ k) = k := by
  unfold waveNumber kinetic
  rw [mul_div_cancel₀ _ (show 2 * μ ≠ 0 by positivity),
    sqrt_mul (sq_nonneg _), sqrt_sq ℏ_nonneg, sqrt_sq hk, mul_div_cancel_left₀ _ ℏ_ne_zero]

/-- Every non-negative energy belongs to the free dispersion curve. -/
theorem kinetic_waveNumber (hμ : 0 < μ) (hE : 0 ≤ E) : kinetic μ (waveNumber μ E) = E := by
  unfold waveNumber kinetic
  rw [div_pow, sq_sqrt (by positivity)]
  field_simp

/-- The density at the energy of an incoming pair, for k ≥ 0. -/
theorem density_kinetic (hμ : 0 < μ) (Ω : ℝ) (hk : 0 ≤ k) :
    density μ Ω (kinetic μ k) = Ω * μ * k / (2 * π ^ 2 * ℏ ^ 2) := by
  rw [density, waveNumber_kinetic hμ hk]

/-- The radial Jacobian dE/dk. -/
theorem hasDerivAt_kinetic (μ k : ℝ) : HasDerivAt (kinetic μ) (ℏ ^ 2 * k / μ) k := by
  refine ((((hasDerivAt_id' k).pow 2).const_mul ((ℏ : ℝ) ^ 2)).div_const (2 * μ)).congr_deriv ?_
  ring

/-- Free kinetic energy increases with the positive wave number. -/
theorem kinetic_mono (hμ : 0 < μ) : MonotoneOn (kinetic μ) (Ioi 0) := by
  intro k hk l _ hkl
  unfold kinetic
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hk) hkl 2) (sq_nonneg _)) (by positivity)

private theorem kinetic_image (hμ : 0 < μ) : kinetic μ '' Ioi 0 = Ioi 0 := by
  have := ℏ_pos
  ext E
  constructor
  · rintro ⟨k, hk, rfl⟩
    change 0 < k at hk
    exact Bogoliubov.kinetic_pos hμ hk.ne'
  · intro hE
    change 0 < E at hE
    refine ⟨waveNumber μ E, ?_, kinetic_waveNumber hμ hE.le⟩
    change 0 < waveNumber μ E
    unfold waveNumber
    positivity

private theorem jacobian_density (hμ : 0 < μ) (Ω : ℝ) (f : ℝ → ℝ) :
    EqOn (fun k => (ℏ ^ 2 * k / μ : ℝ) • (density μ Ω (kinetic μ k) * f (kinetic μ k)))
      (fun k => Ω / (2 * π ^ 2) * (k ^ 2 * f (kinetic μ k))) (Ioi 0) := by
  intro k hk
  dsimp
  rw [density_kinetic hμ Ω (le_of_lt hk)]
  field_simp

/-- **Counting states in energy or wave vector gives the same integral.**
The continuum measure has one state per volume (2π)³/Ω in wave vector space. -/
theorem integral_density (hμ : 0 < μ) (Ω : ℝ) (f : ℝ → ℝ) :
    (∫ E, density μ Ω E * f E) =
      Ω / (2 * π) ^ 3 * ∫ K : Space3, f (kinetic μ ‖K‖) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun k _ => (hasDerivAt_kinetic μ k).hasDerivWithinAt) (kinetic_mono hμ)
    (fun E => density μ Ω E * f E)
  rw [kinetic_image hμ, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun E hE => by rw [density_eq_zero hμ Ω (not_lt.mp hE), zero_mul]),
    setIntegral_congr_fun measurableSet_Ioi (jacobian_density hμ Ω f), integral_const_mul] at h
  rw [h, integral_radial (fun k => f (kinetic μ k))]
  field_simp
  ring

/-- **Absolute convergence in the two variables is equivalent.** In particular
the integral formula can be used for unbounded spectral weights. -/
theorem integrable_density_iff (hμ : 0 < μ) (hΩ : 0 < Ω) (f : ℝ → ℝ) :
    Integrable (fun E => density μ Ω E * f E) ↔
      Integrable (fun K : Space3 => f (kinetic μ ‖K‖)) := by
  have hs : Function.support (fun E => density μ Ω E * f E) ⊆ Ioi 0 := by
    intro E hE
    by_contra h
    exact hE (by simp [density_eq_zero hμ Ω (not_lt.mp h)])
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun k _ => (hasDerivAt_kinetic μ k).hasDerivWithinAt) (kinetic_mono hμ)
    (fun E => density μ Ω E * f E)
  rw [kinetic_image hμ, integrableOn_iff_integrable_of_support_subset hs,
    integrableOn_congr_fun (jacobian_density hμ Ω f) measurableSet_Ioi, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity))] at h
  rw [h, integrable_fun_norm_addHaar (volume : Measure Space3) (f := fun k => f (kinetic μ k))]
  simp [Space3, smul_eq_mul, IntegrableOn]

/-- **The states below ħ²k²/(2μ)** fill a ball of radius k. The count per unit
volume is k³/(6π²), with no spin factor or division by two. -/
theorem states_below (hμ : 0 < μ) (Ω : ℝ) (hk : 0 ≤ k) :
    (∫ E in Iio (kinetic μ k), density μ Ω E) = Ω * k ^ 3 / (6 * π ^ 2) := by
  have ball (K : Space3) :
      (Iio (kinetic μ k)).indicator (1 : ℝ → ℝ) (kinetic μ ‖K‖) =
        (Metric.ball (0 : Space3) k).indicator (1 : Space3 → ℝ) K := by
    simp only [indicator, mem_Iio, kinetic, Metric.mem_ball, dist_zero_right, Pi.one_apply,
      div_lt_div_iff_of_pos_right (show 0 < 2 * μ by positivity),
      mul_lt_mul_iff_right₀ (sq_pos_of_pos ℏ_pos), sq_lt_sq₀ (norm_nonneg K) hk]
  have h := integral_density hμ Ω ((Iio (kinetic μ k)).indicator 1)
  simp_rw [← indicator_mul_right, Pi.one_apply, mul_one, ball] at h
  rw [integral_indicator measurableSet_Iio, integral_indicator_one measurableSet_ball,
    Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)] at h
  rw [h]
  field_simp
  ring

end
end PhyslibColdAtoms.Scattering.RelativeStates
