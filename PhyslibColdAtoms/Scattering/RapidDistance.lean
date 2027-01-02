/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripSettling

/-!
# Radial distance from endpoint estimates on the shell band

## Overview

A fourth power of decay for the amplitude at each endpoint gives an
eighth power for the squared error. Integration over the radius removes
one power. The angular and Fourier factors together contribute a factor
of eight. The two endpoints have different phase gradients, so we keep
the two inverse powers separate until the last numerical estimate.

## Key results

* `shellDistance_endpoint` gives an inverse seventh power bound for the
  squared distance at times from 200 onwards, with a smaller coefficient
  from time 1000 onwards.

## Hypotheses

The sphere radius and kinetic coefficient are one. The input is the
radial shell with wave numbers from 1/8 to 3/8. The amplitude estimate at
both endpoints is required at every positive radius.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private def bandRemainder (t r : ℝ) : ℂ :=
  ∫ k in (1 / 8 : ℝ)..3 / 8, reversePhase (max 2 (1 + r)) t k *
    ((beamBase k * Real.sin (k * min 1 r) : ℝ) : ℂ)

-- The angular error is constant on each sphere.
private lemma radial_bound {t : ℝ} {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0))
    (h : ∀ r : ℝ, 0 < r → ‖bandRemainder t r‖ ^ 2 ≤ w r) :
    shellDistance t ^ 2 ≤ 8 * ∫ r in Ioi 0, w r := by
  have hb := setIntegral_mono_on (integrable_shellDistance t)
    (hw.const_mul ((4 * Real.pi) ^ 3)) measurableSet_Ioi (fun r hr => by
      refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun n =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) (shellBeam_remainder hr n t)))) ?_
      change (∫ _ : Direction, ‖-(4 * Real.pi : ℂ) * bandRemainder t r‖ ^ 2 ∂solidAngle)
        ≤ (4 * Real.pi) ^ 3 * w r
      have he : ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi := by
        rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [integral_const, solidAngle_univ, smul_eq_mul, norm_mul, norm_neg, he]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (h r hr) (by positivity)))
  rw [integral_const_mul] at hb
  refine (shellDistance_sq t).le.trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 1 / (2 * Real.pi) ^ 3)).trans_eq ?_)
  have := Real.pi_pos
  field_simp
  ring

private lemma inverse_eighth {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => 1 / (a + r) ^ 8) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), 1 / (a + r) ^ 8) = 1 / (7 * a ^ 7) := by
  let F (r : ℝ) := (-1 / 7) * (1 / (a + r) ^ 7)
  have hd : ∀ r ∈ Ici 0, HasDerivAt F (1 / (a + r) ^ 8) r := by
    intro r hr
    change 0 ≤ r at hr
    have hi := ((hasDerivAt_id' r).const_add a).fun_pow 7
    have hn : (a + r) ^ 7 ≠ 0 := by positivity
    refine (((hasDerivAt_const r (1 : ℝ)).div hi hn).const_mul (-1 / 7)).congr_deriv ?_
    norm_num
    field_simp
  have hl : Tendsto F atTop (𝓝 0) := by
    have ht := tendsto_atTop_add_const_left atTop a tendsto_id
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).comp ht)
    simpa only [F, Function.comp_apply, id_eq, mul_zero] using hu.const_mul (-1 / 7)
  have hp : ∀ r ∈ Ioi 0, 0 ≤ 1 / (a + r) ^ 8 := fun _ _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp only [F, add_zero]
  ring

-- A weighted sum of squares keeps the larger endpoint coefficient
-- attached to the faster-decaying denominator.
private lemma endpoint_sq {v x y : ℝ} (hv : 0 ≤ v)
    (hb : v ≤ 384 / x ^ 4 + 3456 / y ^ 4) :
    v ^ 2 ≤ 1.1 * 384 ^ 2 * (1 / x ^ 8) + 11 * 3456 ^ 2 * (1 / y ^ 8) := by
  have h (u w : ℝ) : (u + w) ^ 2 ≤ 1.1 * u ^ 2 + 11 * w ^ 2 := by
    linarith only [sq_nonneg (u - 10 * w)]
  refine ((pow_le_pow_left₀ hv hb 2).trans (h _ _)).trans_eq ?_
  ring

private lemma endpoint_integral {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (H : ∀ r : ℝ, 0 < r → ‖bandRemainder t r‖ ≤
      384 / (a * t + r) ^ 4 + 3456 / (b * t + r) ^ 4) :
    shellDistance t ^ 2 ≤
      (8 / 7 * (1.1 * 384 ^ 2 / a ^ 7 + 11 * 3456 ^ 2 / b ^ 7)) / t ^ 7 := by
  obtain ⟨hi, he⟩ := inverse_eighth (mul_pos ha ht)
  obtain ⟨hj, hf⟩ := inverse_eighth (mul_pos hb ht)
  have hx := hi.const_mul (1.1 * 384 ^ 2)
  have hy := hj.const_mul (11 * 3456 ^ 2)
  refine (radial_bound (hx.add hy) (fun r hr => endpoint_sq (norm_nonneg _) (H r hr))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hx hy, integral_const_mul, integral_const_mul, he, hf]
  field_simp

/-- A uniform estimate at both endpoints bounds the squared error by
a constant times the inverse seventh power of time. For times from 1000
onwards the fixed offsets cost a smaller fraction of each denominator. -/
theorem shellDistance_endpoint {t : ℝ} (ht : 200 ≤ t)
    (H : ∀ r : ℝ, 0 < r →
      ‖∫ k in (1 / 8 : ℝ)..3 / 8, reversePhase (max 2 (1 + r)) t k *
        ((beamBase k * Real.sin (k * min 1 r) : ℝ) : ℂ)‖ ≤
      384 / (t / 4 + r - 28) ^ 4 + 3456 / (3 * t / 4 + r - 18) ^ 4) :
    shellDistance t ^ 2 ≤ 1280000000000 / t ^ 7 ∧
      (1000 ≤ t → shellDistance t ^ 2 ≤ 8320000000 / t ^ 7) := by
  have hp : 0 < t := by linarith only [ht]
  have bound {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
      (ha' : a * t ≤ t / 4 - 28) (hb' : b * t ≤ 3 * t / 4 - 18)
      (hc : 8 / 7 * (1.1 * 384 ^ 2 / a ^ 7 + 11 * 3456 ^ 2 / b ^ 7) ≤ C) :
      shellDistance t ^ 2 ≤ C / t ^ 7 := by
    refine le_trans (endpoint_integral ha hb hp ?_) (div_le_div_of_nonneg_right hc (by positivity))
    intro r hr
    refine (H r hr).trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [ha']) _)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hb']) _)
  constructor
  · exact bound (a := 0.11) (b := 0.66) (by norm_num) (by norm_num)
      (by linarith only [ht]) (by linarith only [ht]) (by norm_num)
  · intro hu
    exact bound (a := 0.222) (b := 0.732) (by norm_num) (by norm_num)
      (by linarith only [hu]) (by linarith only [hu]) (by norm_num)

end

end PhyslibColdAtoms.Scattering
