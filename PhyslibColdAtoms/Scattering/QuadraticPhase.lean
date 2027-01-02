/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FreeDecay

/-!
# A squared bound for a quadratic phase without a stationary point

## Overview

The phase `−tk² − sk` has speed `D = s + 2tk`. Two integrations by parts
replace the amplitude `A` by `H / D²`. There is an exact cancellation in
the square of `H`. With `m = 2t/D` and `W = A' − mA`, the difference
`H² − (A'')²` is the derivative of `−3mW²`. Its integral vanishes.
Cauchy–Schwarz now leaves only the integral of `D⁻⁴` and the squared
norm of the second derivative.

## Key results

* `quadraticPhase_bound` separates the packet curvature from the time
  and displacement of the measurement.

## Hypotheses

The real amplitude has two continuous derivatives. It and its first
derivative vanish at both ends of the interval. The speed is positive there
and throughout the interval.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
open scoped Interval

/-- A kinetic phase and a spatial phase travelling in the same direction in wave number. -/
noncomputable def reversePhase (s t k : ℝ) : ℂ :=
  energyPhase 1 t k * Complex.exp (-((k * s : ℝ) : ℂ) * Complex.I)

private lemma phase_deriv (s t k : ℝ) :
    HasDerivAt (reversePhase s t)
      (-Complex.I * ((s + 2 * t * k : ℝ) : ℂ) * reversePhase s t k) k := by
  have h := ((((hasDerivAt_id' k).mul_const s).ofReal_comp.neg).mul_const Complex.I).cexp
  refine ((hasDerivAt_energyPhase 1 t k).mul h).congr_deriv ?_
  unfold reversePhase
  simp only [Pi.neg_apply]
  push_cast
  ring

private lemma phase_parts {a b s t : ℝ} (hab : a ≤ b) {A B B' : ℝ → ℝ}
    (h : ∀ k ∈ Icc a b, A k = (s + 2 * t * k) * B k)
    (hd : ∀ k ∈ Icc a b, HasDerivAt B (B' k) k) (hc : ContinuousOn B' (Icc a b))
    (ha : B a = 0) (hb : B b = 0) :
    ‖∫ k in a..b, reversePhase s t k * A k‖ = ‖∫ k in a..b, reversePhase s t k * B' k‖ := by
  have hp : Continuous (fun k : ℝ =>
      -Complex.I * ((s + 2 * t * k : ℝ) : ℂ) * reversePhase s t k) := by
    unfold reversePhase energyPhase
    fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun k => (B k : ℂ)) (u' := fun k => (B' k : ℂ))
    (fun k hk => (hd k (uIcc_of_le hab ▸ hk)).ofReal_comp)
    (fun k _ => phase_deriv s t k)
    ((Complex.continuous_ofReal.comp_continuousOn hc).intervalIntegrable_of_Icc hab)
    (hp.intervalIntegrable _ _)
  rw [ha, hb, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, zero_sub] at hi
  have he : -Complex.I * (∫ k in a..b, reversePhase s t k * A k) =
      -(∫ k in a..b, reversePhase s t k * B' k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine Eq.trans ?_ (hi.trans ?_)
    · refine intervalIntegral.integral_congr fun k hk => ?_
      rw [h k (uIcc_of_le hab ▸ hk), Complex.ofReal_mul]
      ring
    · congr 1
      exact intervalIntegral.integral_congr fun k _ => mul_comm _ _
  simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using congrArg norm he

private lemma phase_cauchy {a b : ℝ} (hab : a ≤ b) {E : ℝ → ℂ}
    (hu : ∀ k, ‖E k‖ = 1) {H W : ℝ → ℝ} (hh : ContinuousOn H (Icc a b))
    (hw : ContinuousOn W (Icc a b)) :
    ‖∫ k in a..b, E k * ((H k * W k : ℝ) : ℂ)‖ ^ 2 ≤
      (∫ k in a..b, H k ^ 2) * (∫ k in a..b, W k ^ 2) := by
  have hm (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
      MemLp (fun k => ‖f k‖) 2 (volume.restrict (Ioc a b)) := by
    apply MemLp.norm
    have hi : IntegrableOn f (Ioc a b) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
      ((hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc a b))
    Real.HolderConjugate.two_two (f := fun k => ‖H k‖) (g := fun k => ‖W k‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hm H hh) (by simpa using hm W hw)
  have hn := norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b))
    (fun k => E k * ((H k * W k : ℝ) : ℂ))
  simp only [norm_mul, hu, one_mul, Complex.norm_real] at hn
  refine (pow_le_pow_left₀ (norm_nonneg _) (hn.trans hs) 2).trans_eq ?_
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => by positivity),
    Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  simp [Real.norm_eq_abs]

private lemma second_parts_deriv {z W : ℝ → ℝ} {m a k : ℝ}
    (hz : HasDerivAt z (-m * z k) k) (hw : HasDerivAt W (a - m * W k) k) :
    HasDerivAt (fun u => W u * z u ^ 2) ((a - 3 * m * W k) * z k ^ 2) k := by
  refine (hw.fun_mul (hz.fun_pow 2)).congr_deriv ?_
  norm_num
  ring

private lemma boundary_deriv {m W : ℝ → ℝ} {a k : ℝ}
    (hm : HasDerivAt m (-(m k) ^ 2) k) (hw : HasDerivAt W (a - m k * W k) k) :
    HasDerivAt (fun u => -3 * m u * W u ^ 2)
      ((a - 3 * m k * W k) ^ 2 - a ^ 2) k := by
  refine ((hm.const_mul (-3)).fun_mul (hw.fun_pow 2)).congr_deriv ?_
  norm_num
  ring

/-- Two integrations by parts with no loss in the squared norm of the
numerator. The curvature can be computed before choosing `s` and `t`. -/
theorem quadraticPhase_bound {a b s t : ℝ} (hab : a ≤ b)
    (hp : ∀ k ∈ Icc a b, 0 < s + 2 * t * k)
    {A A' A'' : ℝ → ℝ} (hA : ∀ k, HasDerivAt A (A' k) k)
    (hA' : ∀ k, HasDerivAt A' (A'' k) k) (hc : Continuous A'')
    (ha : A a = 0) (hb : A b = 0) (ha' : A' a = 0) (hb' : A' b = 0) :
    ‖∫ k in a..b, reversePhase s t k * A k‖ ^ 2 ≤
      (∫ k in a..b, A'' k ^ 2) * ∫ k in a..b, ((s + 2 * t * k)⁻¹ ^ 2) ^ 2 := by
  let z (k : ℝ) := (s + 2 * t * k)⁻¹
  let m (k : ℝ) := 2 * t * z k
  let W (k : ℝ) := A' k - m k * A k
  let H (k : ℝ) := A'' k - 3 * m k * W k
  have dz (k : ℝ) (hk : k ∈ Icc a b) : HasDerivAt z (-m k * z k) k := by
    refine ((((hasDerivAt_id' k).const_mul (2 * t)).const_add s).inv (hp k hk).ne').congr_deriv ?_
    unfold m z
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  have dm (k : ℝ) (hk : k ∈ Icc a b) : HasDerivAt m (-(m k) ^ 2) k := by
    refine ((dz k hk).const_mul (2 * t)).congr_deriv ?_
    unfold m
    ring
  have dw (k : ℝ) (hk : k ∈ Icc a b) :
      HasDerivAt W (A'' k - m k * W k) k := by
    refine ((hA' k).fun_sub ((dm k hk).fun_mul (hA k))).congr_deriv ?_
    unfold W
    ring
  have cz : ContinuousOn z (Icc a b) := fun k hk => (dz k hk).continuousAt.continuousWithinAt
  have cm : ContinuousOn m (Icc a b) := fun k hk => (dm k hk).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (Icc a b) := fun k hk => (dw k hk).continuousAt.continuousWithinAt
  have ch : ContinuousOn H (Icc a b) :=
    hc.continuousOn.sub (((continuousOn_const (c := (3 : ℝ))).mul cm).mul cw)
  have wa : W a = 0 := by simp [W, ha, ha']
  have wb : W b = 0 := by simp [W, hb, hb']
  have hz (k : ℝ) (hk : k ∈ Icc a b) : (s + 2 * t * k) * z k = 1 :=
    mul_inv_cancel₀ (hp k hk).ne'
  have h₁ := phase_parts (s := s) (t := t) (A := A) (B := fun k => A k * z k)
    (B' := fun k => W k * z k) hab
    (fun k hk => by rw [mul_left_comm, hz k hk, mul_one])
    (fun k hk => ((hA k).fun_mul (dz k hk)).congr_deriv (by unfold W; ring))
    (cw.mul cz) (by simp [ha]) (by simp [hb])
  have h₂ := phase_parts (s := s) (t := t) (A := fun k => W k * z k)
    (B := fun k => W k * z k ^ 2) (B' := fun k => H k * z k ^ 2) hab
    (fun k hk => by linear_combination -W k * z k * hz k hk)
    (fun k hk => second_parts_deriv (dz k hk) (dw k hk))
    (ch.mul (cz.pow 2)) (by simp [wa]) (by simp [wb])
  have hf : ∀ k ∈ [[a, b]], HasDerivAt (fun x => -3 * m x * W x ^ 2)
      (H k ^ 2 - A'' k ^ 2) k := by
    rw [uIcc_of_le hab]
    exact fun k hk => boundary_deriv (dm k hk) (dw k hk)
  have hi : IntervalIntegrable (fun k => H k ^ 2) volume a b := (ch.pow 2).intervalIntegrable_of_Icc hab
  have hj : IntervalIntegrable (fun k => A'' k ^ 2) volume a b := (hc.pow 2).intervalIntegrable a b
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hf (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj, wa, wb] at he
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, sub_eq_zero] at he
  rw [h₁, h₂, ← he]
  exact phase_cauchy (E := reversePhase s t) (W := fun k => z k ^ 2) (H := H) hab
    (fun k => by simp [reversePhase, norm_energyPhase, Complex.norm_exp]) ch (cz.pow 2)

end PhyslibColdAtoms.Scattering
