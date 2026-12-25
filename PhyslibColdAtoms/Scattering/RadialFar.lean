/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RadialPacket
import PhyslibColdAtoms.TimeOfFlight.FarWave

/-!
# A packet of outgoing waves after a long flight

## Overview

The packet `∫ e^{i(kr - ck²t)} A(k) dk` of `RadialPacket` is a free wave on a line. So after a long flight it
is found at `r = 2ckt` with the amplitude `A(k)`, up to a phase and a factor `t^{-1/2}`.

## Key results

* `lineFar` : the packet far away.
* `tendsto_lineFar` : `∫ |outPacket - lineFar|² dr → 0`; `lineFar_facts` : one bound for all times.

## Hypotheses

`A` is continuous on `[k₁, k₂]`, and `c > 0`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter TimeOfFlight
open scoped Topology

variable {c k₁ k₂ : ℝ} {A : ℝ → ℂ}

/-- The amplitudes with the spectrum in cycles, zero outside of the range. -/
noncomputable def lineSpectrum (k₁ k₂ : ℝ) (A : ℝ → ℂ) (w : ℝ) : ℂ := (Icc k₁ k₂).indicator A (2 * Real.pi * w)

lemma lineSpectrum_facts (hA : ContinuousOn A (Icc k₁ k₂)) : Integrable (lineSpectrum k₁ k₂ A) ∧ MemLp (lineSpectrum k₁ k₂ A) 2 := by
  have hπ := Real.pi_pos
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have h1 : Integrable ((Icc k₁ k₂).indicator A) := by
    rw [integrable_indicator_iff measurableSet_Icc]; exact hA.integrableOn_Icc
  have h2 : Integrable (lineSpectrum k₁ k₂ A) := h1.comp_mul_left' hne
  refine ⟨h2, ?_⟩
  refine (h2.norm.const_mul |M|).mono' (h2.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun w => ?_)
    |> (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).2
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [lineSpectrum]
  by_cases hk : 2 * Real.pi * w ∈ Icc k₁ k₂
  · rw [indicator_of_mem hk]; exact (hM _ hk).trans (le_abs_self M)
  · rw [indicator_of_notMem hk, norm_zero]; exact abs_nonneg M

lemma outPacket_eq_wave (hk : k₁ ≤ k₂) (t r : ℝ) : outPacket c k₁ k₂ A t r =
    (2 * Real.pi : ℝ) * TimeOfFlight.wave (2 * c) 1 (0 : ℝ) (lineSpectrum k₁ k₂ A) r t := by
  have hπ := Real.pi_pos
  have h1 := Measure.integral_comp_mul_left (fun k : ℝ => (Icc k₁ k₂).indicator
    (fun k => energyPhase c t k * (Complex.exp (Complex.I * (k * r : ℝ)) * A k)) k) (2 * Real.pi)
  rw [outPacket, intervalIntegral.integral_of_le hk, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, TimeOfFlight.wave]
  have e : ∀ w : ℝ, Complex.exp (Complex.I * TimeOfFlight.phase (2 * c) 1 0 r t w) * lineSpectrum k₁ k₂ A w =
      (Icc k₁ k₂).indicator (fun k => energyPhase c t k * (Complex.exp (Complex.I * (k * r : ℝ)) * A k))
        (2 * Real.pi * w) := fun w => by
    rw [lineSpectrum]
    by_cases hw : 2 * Real.pi * w ∈ Icc k₁ k₂
    · rw [indicator_of_mem hw, indicator_of_mem hw, energyPhase, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [TimeOfFlight.phase, norm_zero, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]
  rw [integral_congr_ae (ae_of_all _ e), h1, abs_of_pos (inv_pos.2 (by positivity : 0 < 2 * Real.pi)),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

/-- The packet on a line after a long flight. -/
noncomputable def lineFar (c k₁ k₂ : ℝ) (A : ℝ → ℂ) (t r : ℝ) : ℂ :=
  (2 * Real.pi : ℝ) * farWave (2 * c) 1 (lineSpectrum k₁ k₂ A) r t

/-- **The packet on a line after a long flight.** -/
theorem tendsto_lineFar (hc : 0 < c) (hk : k₁ ≤ k₂) (hA : ContinuousOn A (Icc k₁ k₂)) :
    Tendsto (fun t => ∫ r, ‖outPacket c k₁ k₂ A t r - lineFar c k₁ k₂ A t r‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := lineSpectrum_facts hA
  have h3 := (tendsto_farWave (ħ := 2 * c) (m := 1) (by positivity) one_pos h1 h2).const_mul ((2 * Real.pi) ^ 2)
  rw [mul_zero] at h3
  refine h3.congr fun t => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [outPacket_eq_wave hk, lineFar, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (by have := Real.pi_pos; positivity)]
  ring

/-- One bound for all times. -/
lemma lineFar_facts (hc : 0 < c) (hk : k₁ ≤ k₂) (hA : ContinuousOn A (Icc k₁ k₂)) {M : ℝ}
    (hM : ∀ k ∈ Icc k₁ k₂, ‖A k‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun r => ‖outPacket c k₁ k₂ A t r - lineFar c k₁ k₂ A t r‖ ^ 2) ∧
      ∫ r, ‖outPacket c k₁ k₂ A t r - lineFar c k₁ k₂ A t r‖ ^ 2 ≤ 8 * Real.pi * (M ^ 2 * (k₂ - k₁)) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := lineSpectrum_facts hA
  have hc2 : 0 < 2 * c := by positivity
  have m1 : MemLp (fun r => outPacket c k₁ k₂ A t r) 2 := by
    simp only [outPacket_eq_wave hk]
    exact (memLp_wave h1 h2 t).const_mul _
  have m2 : MemLp (fun r => lineFar c k₁ k₂ A t r) 2 := (memLp_farWave hc2 one_pos ht h2).const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm (m1.sub m2).aestronglyMeasurable).1 (m1.sub m2), ?_⟩
  have b1 := integral_norm_sq_add_le m1 m2.neg
  simp only [Pi.neg_apply, ← sub_eq_add_neg, norm_neg] at b1
  have e1 : ∫ r, ‖lineFar c k₁ k₂ A t r‖ ^ 2 = ∫ r, ‖outPacket c k₁ k₂ A t r‖ ^ 2 := by
    simp only [outPacket_eq_wave hk, lineFar, norm_mul, mul_pow]
    rw [integral_const_mul, integral_const_mul, (integral_norm_sq_wave_spectrum h1 h2 t).2,
      integral_norm_sq_farWave hc2 one_pos ht]
  have b2 : ∫ k in k₁..k₂, ‖A k‖ ^ 2 ≤ M ^ 2 * (k₂ - k₁) := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := k₁) (b := k₂)
      (f := fun k => ‖A k‖ ^ 2) (C := M ^ 2) fun k hk' => by
        rw [uIoc_of_le hk] at hk'
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM k ⟨hk'.1.le, hk'.2⟩) 2
    rw [abs_of_nonneg (sub_nonneg.2 hk)] at h3
    exact (le_abs_self _).trans h3
  rw [e1, (integral_outPacket hk hA t).2] at b1
  have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 8 * Real.pi)
  linarith

end PhyslibColdAtoms.Scattering
