/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FreeDecay
import PhyslibColdAtoms.Scattering.DirectionsComplete
import PhyslibColdAtoms.Scattering.OpticalTheorem

/-!
# The radial sine integral for a free packet

## Overview

In a spherically symmetric state only the s-wave contributes to the angular
integral. Multiplying the resulting wave by the radius cancels the denominator
of the spherical Bessel function and leaves the sine transform.

## Key results

* `integral_radial_planeWave` gives the exact angular average of a plane wave.
* `IsPacket.integral_radial_kernel` separates the angular and radial integrals.
* `IsPacket.freePacket_radial` evaluates the reduced wave at every positive radius.

## Hypotheses

The continuous momentum amplitude is constant on each sphere and supported in
a bounded band away from zero. The kinetic coefficient is one.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

/-- Only the average of the kernel over each sphere contributes to a radial packet. -/
theorem IsPacket.integral_radial_kernel {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ)
    (hrad : ∀ K K', ‖K‖ = ‖K'‖ → φ K = φ K') (t : ℝ) (n : Direction) {F : Space3 → ℂ}
    (hi : Integrable fun K => energyPhase 1 t ‖K‖ * (φ K * F K)) :
    (∫ K, energyPhase 1 t ‖K‖ * (φ K * F K)) =
      ∫ k in Ioc k₁ k₂, energyPhase 1 t k * φ (k • (n : Space3)) * (k : ℂ) ^ 2 *
        ∫ e : Direction, F (k • (e : Space3)) ∂solidAngle := by
  rw [integral_space_eq hi]
  have hs : Icc k₁ k₂ ⊆ Ioi 0 := fun _ hk => h.pos.trans_le hk.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs ?_,
    integral_Icc_eq_integral_Ioc]
  · refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
    have hk' := h.pos.trans hk.1
    rw [← integral_smul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    dsimp only
    rw [hrad (k • (e : Space3)) (k • (n : Space3)) (by rw [LongTail.norm_ray hk', LongTail.norm_ray hk']),
      LongTail.norm_ray hk', Complex.real_smul]
    push_cast
    ring
  · intro k hk
    have hz : ∀ e : Direction, φ (k • (e : Space3)) = 0 := fun e => h.range _ fun he =>
      hk.2 (by
        change ‖k • (e : Space3)‖ ∈ Icc k₁ k₂ at he
        rwa [LongTail.norm_ray (show 0 < k from hk.1)] at he)
    simp only [hz, zero_mul, mul_zero, integral_zero, smul_zero]

/-- Integrating a plane wave over all propagation directions retains the zeroth term
of its partial-wave expansion. -/
theorem integral_radial_planeWave {x : ℝ} (hx : 0 < x) (n : Direction) :
    (∫ e : Direction, Complex.exp (Complex.I * (x * inner ℝ (e : Space3) (n : Space3) : ℝ))
      ∂solidAngle) = 4 * Real.pi * (Real.sin x / x : ℝ) := by
  let f (l : ℕ) := Complex.I ^ l * (sphBessel l x : ℂ)
  have hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖f l‖ := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
      ((summable_pow_div_doubleFactorial 1 x).mul_left 2)
    simp only [f, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, pow_one]
    refine (mul_le_mul_of_nonneg_left (abs_sphBessel_le l hx) (by positivity)).trans ?_
    have h := doubleFactorial_odd_pos l
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have he (e : Direction) : waveSum f n e =
      Complex.exp (Complex.I * (x * inner ℝ (e : Space3) (n : Space3) : ℝ)) := by
    rw [waveSum, ← (hasSum_planeWave (abs_inner_directions_le e n) hx).tsum_eq]
    refine tsum_congr fun l => ?_
    rw [planeTerm]
    simp only [f, Complex.ofReal_mul]
    ring
  have h := integral_waveSum_mul_legendre hs 0 n n
  simp only [he, legendre_zero, Complex.ofReal_one, mul_one] at h
  simpa only [f, pow_zero, one_mul,
    sphBessel, freeS_zero] using h

/-- A radial free wave is given by the sine integral of the amplitude times the
wave number. The factor `r` absorbs the radial Jacobian in the squared norm. -/
theorem IsPacket.freePacket_radial {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ)
    (hrad : ∀ K K', ‖K‖ = ‖K'‖ → φ K = φ K') {r : ℝ} (hr : 0 < r) (t : ℝ) (n : Direction) :
    (r : ℂ) * freePacket φ 1 t (r • (n : Space3)) =
      (4 * Real.pi : ℂ) * ∫ k in Ioc k₁ k₂,
        energyPhase 1 t k * φ (k • (n : Space3)) * k * Real.sin (k*r) := by
  have cw : Continuous fun K : Space3 =>
      Complex.exp (Complex.I * (inner ℝ K (r • (n : Space3)) : ℝ)) := by fun_prop
  have hi : Integrable fun K => energyPhase 1 t ‖K‖ *
      (φ K * Complex.exp (Complex.I * (inner ℝ K (r • (n : Space3)) : ℝ))) :=
    h.integrable_phase cw.continuousOn
  rw [freePacket, superpose, h.integral_radial_kernel hrad t n hi, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
  have hk' := h.pos.trans hk.1
  have he (e : Direction) : inner ℝ (k • (e : Space3)) (r • (n : Space3)) =
      k * r * inner ℝ (e : Space3) (n : Space3) := by
    rw [inner_smul_left, inner_smul_right, conj_trivial, mul_assoc]
  simp only [he, integral_radial_planeWave (mul_pos hk' hr) n]
  push_cast
  have hr₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

end PhyslibColdAtoms.Scattering
