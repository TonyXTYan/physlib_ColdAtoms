/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CountAtAllTimes
import PhyslibColdAtoms.Scattering.Examples
import PhyslibColdAtoms.Scattering.FreeRadial

/-!
# The radial packet outside a hard sphere

## Overview

An incoming packet depending only on the size of the momentum has no partial
waves beyond the s-wave. Outside the unit sphere the reduced wave at wave
number `k` is proportional to `exp(-ik) sin(k(r-1))`. Its inward component
agrees with the incident wave and its outward component has the phase `exp(-2ik)`.
Integrating over `k` gives the exact packet at any time.

## Key results

* `ShortRange.farFactor_ofShortRange` matches the two descriptions of a
  potential of finite range.
* `hardSphere_radial_factor` evaluates the s-wave with its normalisation.
* `LongTail.wholePacket_radial` projects a radial packet onto the s-wave.
* `hardSphere_wholePacket_radial` gives a single integral for the packet.

## Hypotheses

The incoming amplitude is continuous, radial and supported in a bounded band of
wave numbers away from zero. The general projection assumes a central potential
bounded outside its core and bounded in magnitude by `D/r⁶` from some radius on.
The example has a sphere of radius one, zero potential outside it and kinetic
coefficient one.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter LongTail
open scoped Topology

/-- The limiting complex coefficient agrees with the coefficient calculated
at the boundary of a potential of positive finite range. -/
theorem ShortRange.farFactor_ofShortRange (S : ShortRange) (hR : 0 < S.range)
    {k : ℝ} (hk : 0 < k) (l : ℕ) :
    (LongTail.ofShortRange S).farFactor l k = (S.waveCos l k : ℂ) - Complex.I * S.waveSin l k := by
  let L := LongTail.ofShortRange S
  have hs : Tendsto (L.sineFactor l k) atTop (𝓝 (S.waveCos l k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop S.range] with r hr
    exact (ShortRange.matchWith_eq (fun x => hasDerivAt_freeC l)
      (fun x => hasDerivAt_freeC' l) hk.ne' hR hr).symm
  have hc : Tendsto (L.cosineFactor l k) atTop (𝓝 (S.waveSin l k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop S.range] with r hr
    exact congrArg Neg.neg (ShortRange.matchWith_eq (fun x => hasDerivAt_freeS l)
      (fun x => hasDerivAt_freeS' l) hk.ne' hR hr).symm
  change (L.farSin l k : ℂ) - Complex.I * L.farCos l k = _
  rw [farSin, farCos, hs.limUnder_eq, hc.limUnder_eq]

/-- The s-wave coefficient times the radial wave and the polar Jacobian.
The normalisation retains an incoming component of unchanged phase. -/
theorem hardSphere_radial_factor {k r : ℝ} (hk : 0 < k) (hr : 1 ≤ r) :
    let L := LongTail.ofShortRange (hardSphere 1 (by norm_num))
    (k : ℂ) ^ 2 * (L.waveWeight 0 k * L.radial 0 k r) =
      k * Complex.exp (-(k : ℂ) * Complex.I) * Real.sin (k * (r - 1)) := by
  let S := hardSphere 1 (by norm_num)
  have hR : 0 < S.range := zero_lt_one
  have hu : S.radial 0 k S.range = 0 := by
    change S.radial 0 k S.core = 0
    rw [ShortRange.radial, S.regular_core _ k hR.ne', mul_zero]
  have hp : S.radialSlope 0 k S.range = 1 := by
    change S.radialSlope 0 k S.core = 1
    rw [ShortRange.radialSlope, S.regular_core _ k hR.ne', S.flux_core _ k hR.ne']
    simp [S]
  have ha : S.waveCos 0 k = Real.cos k / k := by
    rw [ShortRange.waveCos, ShortRange.matchWith, hu, hp, freeC_zero]
    simp [S]
  have hb : S.waveSin 0 k = -(Real.sin k / k) := by
    rw [ShortRange.waveSin, ShortRange.matchWith, hu, hp, freeS_zero]
    simp [S]
  have hu' : (LongTail.ofShortRange S).radial 0 k r = Real.sin (k * (r - 1)) / k := by
    change S.radial 0 k r = _
    rw [(ShortRange.wave_outside hk.ne' hR 0 hr).1, ha, hb, freeS_zero, freeC_zero,
      mul_sub k r, mul_one, Real.sin_sub]
    ring
  have he : (LongTail.ofShortRange S).farFactor 0 k = Complex.exp (k * Complex.I) / k := by
    rw [S.farFactor_ofShortRange hR hk, ha, hb, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos]
    ring
  change (k : ℂ) ^ 2 * ((LongTail.ofShortRange S).waveWeight 0 k *
    (LongTail.ofShortRange S).radial 0 k r) = _
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hE := Complex.exp_ne_zero ((k : ℂ) * Complex.I)
  rw [waveWeight, he, hu', neg_mul, Complex.exp_neg, Complex.ofReal_div]
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one]
  field_simp

/-- Averaging over the incident direction retains just the zeroth partial wave. -/
private lemma integral_waveInSpace {L : LongTail} {D R k₁ k₂ r k : ℝ}
    (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
    {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (hk : k ∈ Icc k₁ k₂) (hr : L.core < r)
    (n : Direction) :
    (r : ℂ) * (∫ e : Direction, L.waveInSpace k (e : Space3) (r • (n : Space3)) ∂solidAngle) =
      4 * Real.pi * (L.waveWeight 0 k * L.radial 0 k r) := by
  obtain ⟨m, hm, hb⟩ := exists_waveWeight_bound hR hD h hr
  let f (l : ℕ) := L.waveWeight l k * L.radial l k r / (2 * l + 1 : ℂ)
  have hc (l : ℕ) : (2 * l + 1 : ℂ) * f l = L.waveWeight l k * L.radial l k r :=
    mul_div_cancel₀ _ (by exact_mod_cast (show (2 * (l : ℝ) + 1) ≠ 0 by positivity))
  have hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * ‖f l‖ := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_) hm
    have he : ‖(2 * l + 1 : ℂ)‖ = 2 * (l : ℝ) + 1 := by
      rw [show (2 * l + 1 : ℂ) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← he, ← norm_mul, hc]
    exact hb l k hk
  have he (e : Direction) :
      waveSum f n e = (r : ℂ) * L.waveInSpace k (e : Space3) (r • (n : Space3)) := by
    rw [waveSum_symm, waveSum, waveInSpace, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [hc, spaceTerm_ray l k _ n (L.core_nonneg.trans_lt hr), mul_right_comm]
  have ha := integral_waveSum_mul_legendre hs 0 n n
  simp only [he, legendre_zero, Complex.ofReal_one, mul_one, integral_const_mul] at ha
  simpa only [f, Nat.cast_zero, mul_zero, zero_add, div_one] using ha

/-- The interacting packet of a radial incident amplitude reduces to one integral
over the s-wave and the incident band of wave numbers. -/
theorem LongTail.wholePacket_radial {L : LongTail} {D R k₁ k₂ : ℝ}
    (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
    {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ)
    (hrad : ∀ K K', ‖K‖ = ‖K'‖ → φ K = φ K') (t : ℝ) {r : ℝ} (hr : L.core < r)
    (n : Direction) :
    (r : ℂ) * L.wholePacket φ 1 t (r • (n : Space3)) =
      (4 * Real.pi : ℂ) * ∫ k in Ioc k₁ k₂, energyPhase 1 t k * φ (k • (n : Space3)) *
        ((k : ℂ) ^ 2 * (L.waveWeight 0 k * L.radial 0 k r)) := by
  have hx : L.core < ‖r • (n : Space3)‖ := by rw [norm_ray (L.core_nonneg.trans_lt hr)]; exact hr
  have hi := h.integrable_phase (c := 1) (t := t) (continuousOn_waveInSpace_vector hR hD h hx)
  rw [wholePacket, indicator_of_mem hx, packet, superpose, h.integral_radial_kernel hrad t n hi,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
  have hk' := h.pos.trans hk.1
  simp only [norm_ray hk', inv_smul_smul₀ hk'.ne']
  have ha := integral_waveInSpace hR hD h (Ioc_subset_Icc_self hk) hr n
  linear_combination (energyPhase 1 t k * φ (k • (n : Space3)) * (k : ℂ) ^ 2) * ha

/-- The exact exterior packet of the unit hard sphere for every radial input
in a bounded band of positive wave numbers. -/
theorem hardSphere_wholePacket_radial {k₁ k₂ : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ)
    (hrad : ∀ K K', ‖K‖ = ‖K'‖ → φ K = φ K') (t : ℝ) {r : ℝ} (hr : 1 < r) (n : Direction) :
    (r : ℂ) * (LongTail.ofShortRange (hardSphere 1 (by norm_num))).wholePacket φ 1 t (r • (n : Space3)) =
      (4 * Real.pi : ℂ) * ∫ k in Ioc k₁ k₂, energyPhase 1 t k * φ (k • (n : Space3)) * k *
        Complex.exp (-(k : ℂ) * Complex.I) * Real.sin (k * (r - 1)) := by
  let S := hardSphere 1 (by norm_num)
  rw [LongTail.wholePacket_radial S.core_lt_ofShortRange S.tail_ofShortRange h hrad t hr]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun k hk => ?_
  rw [hardSphere_radial_factor (h.pos.trans hk.1) hr.le]
  ring

end PhyslibColdAtoms.Scattering
