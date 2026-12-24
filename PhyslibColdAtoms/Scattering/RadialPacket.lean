/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EnergyAverage
import PhyslibColdAtoms.TimeOfFlight.FarField
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# A packet of outgoing waves

## Overview

The packet `∫ e^{i(kr - ck²t)} A(k) dk` of outgoing waves with wave numbers from `k₁ > 0` to `k₂` flies
towards larger `r`. Its whole probability is `2π ∫ |A|² dk` at every time. At late times all of it is
beyond any distance, and at early times none of it.

## Key results

* `integral_outPacket` : Plancherel's theorem for the packet.
* `tendsto_outPacket_behind` : **nothing stays behind**. Smooth amplitudes by one integration by parts,
  all others because the probability is conserved.
* `tendsto_outPacket_late`, `tendsto_outPacket_early` : the probability beyond a distance.

## Hypotheses

`A` is continuous on `[k₁, k₂]`, with `0 < k₁`, and `c > 0`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter FourierTransform
open scoped Topology Interval

/-- The packet `∫ e^{i(kr - ck²t)} A(k) dk` of outgoing waves with wave numbers from `k₁` to `k₂`. -/
noncomputable def outPacket (c k₁ k₂ : ℝ) (A : ℝ → ℂ) (t r : ℝ) : ℂ :=
  ∫ k in k₁..k₂, energyPhase c t k * (Complex.exp (Complex.I * (k * r : ℝ)) * A k)

variable {c k₁ k₂ : ℝ} {A B : ℝ → ℂ}

private lemma norm_wave (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℝ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

private lemma continuousOn_integrand (hA : ContinuousOn A (Icc k₁ k₂)) (t r : ℝ) :
    ContinuousOn (fun k => energyPhase c t k * (Complex.exp (Complex.I * (k * r : ℝ)) * A k)) (Icc k₁ k₂) :=
  (continuous_energyPhase c t).continuousOn.mul
    ((by fun_prop : Continuous fun k : ℝ => Complex.exp (Complex.I * (k * r : ℝ))).continuousOn.mul hA)

lemma outPacket_sub (hk : k₁ ≤ k₂) (hA : ContinuousOn A (Icc k₁ k₂)) (hB : ContinuousOn B (Icc k₁ k₂))
    (t r : ℝ) : outPacket c k₁ k₂ (fun k => A k - B k) t r =
      outPacket c k₁ k₂ A t r - outPacket c k₁ k₂ B t r := by
  rw [outPacket, outPacket, outPacket, ← intervalIntegral.integral_sub
    ((continuousOn_integrand hA t r).intervalIntegrable_of_Icc hk)
    ((continuousOn_integrand hB t r).intervalIntegrable_of_Icc hk)]
  exact intervalIntegral.integral_congr fun k _ => by ring

/-- **Plancherel for the packet**: the probability is `2π ∫ |A|² dk` at every time. -/
theorem integral_outPacket (hk : k₁ ≤ k₂) (hA : ContinuousOn A (Icc k₁ k₂)) (t : ℝ) :
    Integrable (fun r => ‖outPacket c k₁ k₂ A t r‖ ^ 2) ∧
      ∫ r, ‖outPacket c k₁ k₂ A t r‖ ^ 2 = 2 * Real.pi * ∫ k in k₁..k₂, ‖A k‖ ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = (Icc k₁ k₂).indicator fun k => energyPhase c t k * A k := ⟨_, rfl⟩
  have hc : ContinuousOn (fun k => energyPhase c t k * A k) (Icc k₁ k₂) :=
    (continuous_energyPhase c t).continuousOn.mul hA
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h1 : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Icc]
    exact hc.integrableOn_Icc
  have h2 : MemLp g 2 := by
    rw [hg, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    have hm : AEStronglyMeasurable (fun k => energyPhase c t k * A k) (volume.restrict (Icc k₁ k₂)) :=
      hc.aestronglyMeasurable measurableSet_Icc
    have hb : ∀ᵐ k ∂(volume.restrict (Icc k₁ k₂)), ‖energyPhase c t k * A k‖ ≤ M :=
      (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hM)
    exact MemLp.of_bound hm M hb
  have e : ∀ r, outPacket c k₁ k₂ A t r = 𝓕 g (-(2 * Real.pi)⁻¹ * r) := fun r => by
    rw [Real.fourier_eq', outPacket, intervalIntegral.integral_of_le hk, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [hg]
    by_cases hkm : k ∈ Icc k₁ k₂
    · rw [indicator_of_mem hkm, indicator_of_mem hkm, smul_eq_mul]
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have e1 : Complex.exp (((-2 * Real.pi * inner ℝ k (-(2 * Real.pi)⁻¹ * r) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * (k * r : ℝ)) := by
        congr 1
        simp only [RCLike.inner_apply, conj_trivial]
        push_cast
        field_simp
      rw [e1]; ring
    · rw [indicator_of_notMem hkm, indicator_of_notMem hkm, smul_zero]
  have hne : -(2 * Real.pi)⁻¹ ≠ 0 := by have := Real.pi_pos; exact neg_ne_zero.2 (by positivity)
  have i1 : Integrable fun w => ‖𝓕 g w‖ ^ 2 := (TimeOfFlight.memLp_fourier h1 h2).integrable_norm_pow two_ne_zero
  simp only [e]
  refine ⟨i1.comp_mul_left' hne, ?_⟩
  rw [Measure.integral_comp_mul_left (fun w => ‖𝓕 g w‖ ^ 2), TimeOfFlight.integral_norm_sq_fourier h1 h2,
    intervalIntegral.integral_of_le hk, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  have hπ := Real.pi_pos
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [hg]
  by_cases hkm : k ∈ Icc k₁ k₂
  · rw [indicator_of_mem hkm, indicator_of_mem hkm, norm_mul, norm_energyPhase, one_mul]
  · rw [indicator_of_notMem hkm, indicator_of_notMem hkm, norm_zero]; norm_num

/-- Integration by parts, as a bound. -/
private lemma norm_integral_parts_le {a b m m' : ℝ} (hab : a ≤ b) {E E' V V' : ℝ → ℂ}
    (dV : ∀ k ∈ Icc a b, HasDerivAt V (V' k) k) (dE : ∀ k, HasDerivAt E (E' k) k)
    (cV' : ContinuousOn V' (Icc a b)) (cE' : Continuous E') (nE : ∀ k, ‖E k‖ = 1)
    (bV : ∀ k ∈ Icc a b, ‖V k‖ ≤ m) (bV' : ∀ k ∈ Icc a b, ‖V' k‖ ≤ m') :
    ‖∫ k in a..b, V k * E' k‖ ≤ 2 * m + m' * (b - a) := by
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := V) (v := E) (u' := V') (v' := E')
    (a := a) (b := b) (fun k hk => dV k (uIcc_of_le hab ▸ hk)) (fun k _ => dE k)
    (cV'.intervalIntegrable_of_Icc hab) (cE'.intervalIntegrable _ _)
  rw [parts]
  have b1 : ‖∫ k in a..b, V' k * E k‖ ≤ m' * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun k hk' => ?_
    rw [uIoc_of_le hab] at hk'
    rw [norm_mul, nE, mul_one]
    exact bV' k ⟨hk'.1.le, hk'.2⟩
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at b1
  have b4 : ‖V b * E b - V a * E a‖ ≤ m + m := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, nE, nE, mul_one, mul_one]
    exact add_le_add (bV b (right_mem_Icc.2 hab)) (bV a (left_mem_Icc.2 hab))
  refine (norm_sub_le _ _).trans ((add_le_add b4 b1).trans (le_of_eq ?_))
  ring

/-- The phase `kr - ck²t` changes at the rate `r - 2ckt`. -/
private lemma hasDerivAt_phase (c t r k : ℝ) :
    HasDerivAt (fun k => energyPhase c t k * Complex.exp (Complex.I * (k * r : ℝ)))
      (energyPhase c t k * Complex.exp (Complex.I * (k * r : ℝ)) * (-Complex.I * (2 * c * k * t - r : ℝ))) k := by
  have h1 : HasDerivAt (fun k : ℝ => Complex.I * ((k * r - c * k ^ 2 * t : ℝ) : ℂ))
      (Complex.I * ((r - 2 * c * k * t : ℝ) : ℂ)) k := by
    refine HasDerivAt.const_mul _ (HasDerivAt.ofReal_comp ?_)
    refine (((hasDerivAt_id' k).mul_const r).sub (((hasDerivAt_pow 2 k).const_mul c).mul_const t)).congr_deriv ?_
    push_cast; ring
  have e : ∀ k : ℝ, energyPhase c t k * Complex.exp (Complex.I * (k * r : ℝ)) =
      Complex.exp (Complex.I * ((k * r - c * k ^ 2 * t : ℝ) : ℂ)) := fun k => by
    rw [energyPhase, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e, funext e]
  refine h1.cexp.congr_deriv ?_
  push_cast; ring

/-- The amplitude divided by the rate of the phase. -/
private lemma amplitude_div_rate {q c' M M' T N : ℝ} {P P' : ℝ → ℂ} {s : Set ℝ} (hc' : 0 ≤ c') (hT : 0 < T)
    (hM : 0 ≤ M) (hP : ∀ k, HasDerivAt P (P' k) k) (hP' : Continuous P')
    (bP : ∀ k ∈ s, ‖P k‖ ≤ M) (bP' : ∀ k ∈ s, ‖P' k‖ ≤ M') (hN : c' ≤ N * T)
    (hs : ∀ k ∈ s, T ≤ c' * k - q) :
    ∃ V V' : ℝ → ℂ, (∀ k, V k = P k * (Complex.I * ((c' * k - q)⁻¹ : ℝ))) ∧
      (∀ k ∈ s, HasDerivAt V (V' k) k) ∧ ContinuousOn V' s ∧ (∀ k ∈ s, ‖V k‖ ≤ M / T) ∧
      ∀ k ∈ s, ‖V' k‖ ≤ (M' + N * M) / T := by
  have hs0 : ∀ k ∈ s, 0 < c' * k - q := fun k hk => hT.trans_le (hs k hk)
  have cP : Continuous P := continuous_iff_continuousAt.2 fun k => (hP k).continuousAt
  have cq : Continuous fun k : ℝ => c' * k - q := by fun_prop
  have cs : ContinuousOn (fun k : ℝ => (c' * k - q)⁻¹) s :=
    ContinuousOn.inv₀ (f := fun k : ℝ => c' * k - q) cq.continuousOn fun k hk => (hs0 k hk).ne'
  have cs2 : ContinuousOn (fun k : ℝ => -c' / (c' * k - q) ^ 2) s :=
    ContinuousOn.div (g := fun k : ℝ => (c' * k - q) ^ 2) continuousOn_const (cq.pow 2).continuousOn
      fun k hk => pow_ne_zero 2 (hs0 k hk).ne'
  refine ⟨fun k => P k * (Complex.I * ((c' * k - q)⁻¹ : ℝ)), fun k => P' k * (Complex.I * ((c' * k - q)⁻¹ : ℝ)) +
      P k * (Complex.I * ((-c' / (c' * k - q) ^ 2 : ℝ) : ℂ)), fun _ => rfl, fun k hk => ?_, ?_, fun k hk => ?_,
        fun k hk => ?_⟩
  · have h1 : HasDerivAt (fun k : ℝ => c' * k - q) c' k := by
      simpa using ((hasDerivAt_id' k).const_mul c').sub_const q
    exact (hP k).mul (((h1.inv (hs0 k hk).ne').ofReal_comp).const_mul Complex.I)
  · exact (hP'.continuousOn.mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn cs))).add
      (cP.continuousOn.mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn cs2)))
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (hs0 k hk).le, ← div_eq_mul_inv]
    have := bP k hk
    have := hs k hk
    gcongr
  · have h1 := bP k hk
    have h2 := bP' k hk
    have h3 := hs k hk
    have h4 := hs0 k hk
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, norm_inv, Real.norm_of_nonneg h4.le, norm_div, norm_neg, norm_pow,
      Real.norm_of_nonneg h4.le, Real.norm_of_nonneg hc']
    have hN0 : 0 ≤ N := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) hT
      linarith
    have h5 : c' / (c' * k - q) ^ 2 ≤ N / T := by
      rw [div_le_div_iff₀ (by positivity) hT]
      calc c' * T ≤ N * T * T := by gcongr
        _ = N * (T * T) := by ring
        _ ≤ N * (c' * k - q) ^ 2 := by rw [pow_two]; gcongr
    have hM' : 0 ≤ M' := (norm_nonneg _).trans h2
    calc ‖P' k‖ * (c' * k - q)⁻¹ + ‖P k‖ * (c' / (c' * k - q) ^ 2)
        ≤ M' * T⁻¹ + M * (N / T) := by gcongr
      _ = _ := by field_simp

/-- Away from where the packet flies it is small: one integration by parts. -/
private lemma norm_outPacket_le (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) (hc : 0 < c) {P P' : ℝ → ℂ}
    (hP : ∀ k, HasDerivAt P (P' k) k) (hP' : Continuous P') : ∃ C, 0 ≤ C ∧ ∀ t r, 0 < t → r ≤ c * k₁ * t →
      ‖outPacket c k₁ k₂ P t r‖ ≤ C / (2 * c * k₁ * t - r) := by
  have cP : Continuous P := continuous_iff_continuousAt.2 fun k => (hP k).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (cP.continuousOn (s := Icc k₁ k₂))
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP'.continuousOn (s := Icc k₁ k₂))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k₁ (left_mem_Icc.2 hk))
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' k₁ (left_mem_Icc.2 hk))
  have hkk : 0 ≤ k₂ - k₁ := sub_nonneg.2 hk
  refine ⟨2 * M + (M' + 2 / k₁ * M) * (k₂ - k₁), by positivity, fun t r ht hr => ?_⟩
  have hT : 0 < 2 * c * k₁ * t - r := by nlinarith [mul_pos (mul_pos hc hk₁) ht]
  obtain ⟨V, V', hV, dV, cV', bV, bV'⟩ := amplitude_div_rate (q := r) (c' := 2 * c * t) (M := M) (M' := M')
    (T := 2 * c * k₁ * t - r) (N := 2 / k₁) (s := Icc k₁ k₂) (by positivity) hT hM0 hP hP' hM hM' (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk₁]; linarith) (fun k hk => by
      have := mul_le_mul_of_nonneg_left hk.1 (by positivity : 0 ≤ 2 * c * t)
      linarith)
  have h := norm_integral_parts_le hk dV (hasDerivAt_phase c t r) cV' (by
      have := continuous_energyPhase c t
      fun_prop) (fun k => by rw [norm_mul, norm_energyPhase, norm_wave, one_mul]) bV bV'
  have e1 : outPacket c k₁ k₂ P t r = ∫ k in k₁..k₂, V k * (energyPhase c t k *
      Complex.exp (Complex.I * (k * r : ℝ)) * (-Complex.I * (2 * c * k * t - r : ℝ))) := by
    refine intervalIntegral.integral_congr fun k hk' => ?_
    rw [uIcc_of_le hk] at hk'
    have h1 := mul_le_mul_of_nonneg_left hk'.1 (by positivity : 0 ≤ 2 * c * t)
    have h0 : ((2 * c * t * k - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    rw [hV, Complex.ofReal_inv, show 2 * c * k * t - r = 2 * c * t * k - r by ring]
    have h2 := inv_mul_cancel₀ h0
    linear_combination (P k * energyPhase c t k * Complex.exp (Complex.I * (k * r : ℝ))) * Complex.I_sq +
      (P k * energyPhase c t k * Complex.exp (Complex.I * (k * r : ℝ))) * Complex.I ^ 2 * h2
  rw [e1]
  refine h.trans (le_of_eq ?_)
  ring

/-- The tail of `C²/(T + s)²` beyond `a`. -/
private lemma integral_tail {C T a : ℝ} (hT : 0 < T + a) :
    IntegrableOn (fun s => (C / (T + s)) ^ 2) (Ioi a) ∧ ∫ s in Ioi a, (C / (T + s)) ^ 2 = C ^ 2 / (T + a) := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun s => -(C ^ 2 / (T + s))) ((C / (T + x)) ^ 2) x := fun x hx => by
    have hx : a ≤ x := hx
    have h0 : T + x ≠ 0 := by linarith
    refine ((hasDerivAt_const x (C ^ 2)).div ((hasDerivAt_id' x).const_add T) h0).neg.congr_deriv ?_
    field_simp
    ring
  have hl : Tendsto (fun s => -(C ^ 2 / (T + s))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := C ^ 2)).div_atTop (tendsto_atTop_add_const_left atTop T tendsto_id)
    simpa using this.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => sq_nonneg _) hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => sq_nonneg _) hl]
  ring

/-- A continuous amplitude is close to a smooth one. -/
private lemma exists_smooth_near (hA : ContinuousOn A (Icc k₁ k₂)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P P' : ℝ → ℂ, (∀ k, HasDerivAt P (P' k) k) ∧ Continuous P' ∧ ∀ k ∈ Icc k₁ k₂, ‖A k - P k‖ ≤ δ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn k₁ k₂ (fun k => (A k).re)
    (Complex.continuous_re.comp_continuousOn hA) (δ / 2) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn k₁ k₂ (fun k => (A k).im)
    (Complex.continuous_im.comp_continuousOn hA) (δ / 2) (by positivity)
  refine ⟨fun k => (p.eval k : ℝ) + (q.eval k : ℝ) * Complex.I,
    fun k => (p.derivative.eval k : ℝ) + (q.derivative.eval k : ℝ) * Complex.I, fun k => ?_, ?_, fun k hk => ?_⟩
  · exact (p.hasDerivAt k).ofReal_comp.add ((q.hasDerivAt k).ofReal_comp.mul_const _)
  · exact (Complex.continuous_ofReal.comp p.derivative.continuous).add
      ((Complex.continuous_ofReal.comp q.derivative.continuous).mul continuous_const)
  · have e : A k - ((p.eval k : ℝ) + (q.eval k : ℝ) * Complex.I) =
        (((A k).re - p.eval k : ℝ) : ℂ) + (((A k).im - q.eval k : ℝ) : ℂ) * Complex.I := by
      nth_rw 1 [← Complex.re_add_im (A k)]
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_sub_comm, abs_sub_comm (A k).im]
    linarith [hp k hk, hq k hk]

/-- **Nothing stays behind**: at late times the packet has left every region `r ≤ -a`, here with
`s = -r`. -/
theorem tendsto_outPacket_behind (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) (hc : 0 < c)
    (hA : ContinuousOn A (Icc k₁ k₂)) (a : ℝ) :
    Tendsto (fun t => ∫ s in Ioi a, ‖outPacket c k₁ k₂ A t (-s)‖ ^ 2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hkk : 0 ≤ k₂ - k₁ := sub_nonneg.2 hk
  have hπ := Real.pi_pos
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * Real.pi * (k₂ - k₁) * δ ^ 2 < ε / 2 := by
    have h1 : Tendsto (fun δ : ℝ => 4 * Real.pi * (k₂ - k₁) * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ => 4 * Real.pi * (k₂ - k₁) * δ ^ 2 := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h3, h4⟩ := ((h1.eventually_lt_const (half_pos hε)).and self_mem_nhdsWithin).exists
    exact ⟨δ, h4, h3⟩
  obtain ⟨P, P', hP, hP', hAP⟩ := exists_smooth_near hA hδ0
  have cP : Continuous P := continuous_iff_continuousAt.2 fun k => (hP k).continuousAt
  obtain ⟨C, hC0, hC⟩ := norm_outPacket_le hk₁ hk hc hP hP'
  have ht1 : Tendsto (fun t => 2 * c * k₁ * t + a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  have ht2 : Tendsto (fun t => 2 * (C ^ 2 / (2 * c * k₁ * t + a))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C ^ 2)).div_atTop ht1).const_mul 2
  have ht3 : Tendsto (fun t => c * k₁ * t + a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht2.eventually_lt_const (half_pos hε), ht3.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with t h1 h2 ht
  obtain ⟨i1, j1⟩ := integral_outPacket (c := c) hk (hA.sub cP.continuousOn) t
  obtain ⟨i2, -⟩ := integral_outPacket (c := c) hk hA t
  have hTa : 0 < 2 * c * k₁ * t + a := by nlinarith [mul_pos (mul_pos hc hk₁) ht]
  obtain ⟨i3, j3⟩ := integral_tail (C := C) hTa
  have b1 : ∫ k in k₁..k₂, ‖A k - P k‖ ^ 2 ≤ δ ^ 2 * (k₂ - k₁) := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := k₁) (b := k₂)
      (f := fun k => ‖A k - P k‖ ^ 2) (C := δ ^ 2) fun k hk' => by
        rw [uIoc_of_le hk] at hk'
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hAP k ⟨hk'.1.le, hk'.2⟩) 2
    rw [abs_of_nonneg hkk] at h3
    exact (le_abs_self _).trans h3
  have i1' : Integrable fun s => ‖outPacket c k₁ k₂ (fun k => A k - P k) t (-s)‖ ^ 2 := i1.comp_neg
  have b2 : ∫ s in Ioi a, ‖outPacket c k₁ k₂ (fun k => A k - P k) t (-s)‖ ^ 2 ≤
      2 * Real.pi * (δ ^ 2 * (k₂ - k₁)) := by
    refine (setIntegral_le_integral i1' (ae_of_all _ fun s => sq_nonneg _)).trans ?_
    rw [integral_neg_eq_self (fun s => ‖outPacket c k₁ k₂ (fun k => A k - P k) t s‖ ^ 2)]
    refine j1.le.trans (mul_le_mul_of_nonneg_left b1 (by positivity))
  have b3 : ∫ s in Ioi a, ‖outPacket c k₁ k₂ A t (-s)‖ ^ 2 ≤
      ∫ s in Ioi a, (2 * ‖outPacket c k₁ k₂ (fun k => A k - P k) t (-s)‖ ^ 2 +
        2 * (C / (2 * c * k₁ * t + s)) ^ 2) := by
    refine setIntegral_mono_on i2.comp_neg.integrableOn ((i1'.integrableOn.const_mul 2).add (i3.const_mul 2))
      measurableSet_Ioi fun s hs => ?_
    have hs : a < s := hs
    have h3 := hC t (-s) ht (by linarith)
    rw [sub_neg_eq_add] at h3
    have h4 := outPacket_sub (c := c) hk hA cP.continuousOn t (-s)
    have h5 : ‖outPacket c k₁ k₂ A t (-s)‖ ≤ ‖outPacket c k₁ k₂ (fun k => A k - P k) t (-s)‖ +
        C / (2 * c * k₁ * t + s) := by
      have h6 := norm_add_le (outPacket c k₁ k₂ (fun k => A k - P k) t (-s)) (outPacket c k₁ k₂ P t (-s))
      rw [h4, sub_add_cancel, ← h4] at h6
      linarith
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h5 2, sq_nonneg
      (‖outPacket c k₁ k₂ (fun k => A k - P k) t (-s)‖ - C / (2 * c * k₁ * t + s))]
  rw [integral_add (i1'.integrableOn.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const_mul,
    j3] at b3
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun s => sq_nonneg _)]
  linarith

/-- At late times the packet is beyond any distance, with its whole probability. -/
theorem tendsto_outPacket_late (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) (hc : 0 < c)
    (hA : ContinuousOn A (Icc k₁ k₂)) (b : ℝ) :
    Tendsto (fun t => ∫ r in Ioi b, ‖outPacket c k₁ k₂ A t r‖ ^ 2) atTop
      (𝓝 (2 * Real.pi * ∫ k in k₁..k₂, ‖A k‖ ^ 2)) := by
  have h := (tendsto_outPacket_behind hk₁ hk hc hA (-b)).const_sub (2 * Real.pi * ∫ k in k₁..k₂, ‖A k‖ ^ 2)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  obtain ⟨i1, j1⟩ := integral_outPacket (c := c) hk hA t
  rw [integral_comp_neg_Ioi (-b) (fun r => ‖outPacket c k₁ k₂ A t r‖ ^ 2), neg_neg, ← j1,
    ← integral_add_compl measurableSet_Iic i1, compl_Iic]
  ring

/-- At early times there is nothing beyond any distance. -/
theorem tendsto_outPacket_early (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) (hc : 0 < c)
    (hA : ContinuousOn A (Icc k₁ k₂)) (b : ℝ) :
    Tendsto (fun t => ∫ r in Ioi b, ‖outPacket c k₁ k₂ A t r‖ ^ 2) atBot (𝓝 0) := by
  have h := (tendsto_outPacket_behind hk₁ hk hc (A := fun k => (starRingEnd ℂ) (A k))
    (Complex.continuous_conj.comp_continuousOn hA) b).comp tendsto_neg_atBot_atTop
  refine h.congr fun t => setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have e : outPacket c k₁ k₂ (fun k => (starRingEnd ℂ) (A k)) (-t) (-r) =
      (starRingEnd ℂ) (outPacket c k₁ k₂ A t r) := by
    rw [outPacket, outPacket, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun k _ => ?_
    simp only [map_mul, energyPhase, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    · push_cast; ring
    · congr 1; push_cast; ring_nf
  change ‖outPacket c k₁ k₂ (fun k => (starRingEnd ℂ) (A k)) (-t) (-r)‖ ^ 2 = _
  rw [e, RCLike.norm_conj]

end PhyslibColdAtoms.Scattering
