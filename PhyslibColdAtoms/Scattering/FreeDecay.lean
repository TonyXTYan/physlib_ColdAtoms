/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FreeSlopes

/-!
# How fast a free packet leaves a place

## Overview

A free packet `Ψ(x, t) = ∫ θ(K) e^{iK·x} e^{-ic|K|²t} dK` without slow atoms leaves every bounded region. If the
amplitude `θ` has two slopes along each ray from the origin, two integrations by parts over the energy give
`|Ψ(x, t)| ≤ C M (1 + |x|)²/t²`, where `M` bounds the amplitude and its two slopes.

## Key results

* `RayBounds` : an amplitude with two bounded slopes along each ray.
* `IsPacket.norm_freePacket_le` : **the packet leaves every place at least as fast as `1/t²`**.
* `RayBounds.axis_mul` : the same for the slopes of the packet in space.

## Hypotheses

The amplitude is zero except for wave numbers from `k₁ > 0` to `k₂`. No slope in the direction of `K` across the rays is
needed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval

/-- **An amplitude with two slopes along each ray** from the origin. `M` bounds it and both slopes. -/
structure RayBounds (M : ℝ) (θ : Space3 → ℂ) : Prop where
  smooth : ∀ n : Direction, ContDiff ℝ 2 fun r : ℝ => θ (r • (n : Space3))
  size : ∀ K, ‖θ K‖ ≤ M
  slope : ∀ (n : Direction) r, ‖deriv (fun r : ℝ => θ (r • (n : Space3))) r‖ ≤ M
  slope₂ : ∀ (n : Direction) r, ‖deriv (deriv fun r : ℝ => θ (r • (n : Space3))) r‖ ≤ M

/-! ## A. One ray -/

lemma hasDerivAt_energyPhase (c t k : ℝ) : HasDerivAt (energyPhase c t) (-(2 * Complex.I * c * t) * k * energyPhase c t k) k := by
  have h1 : HasDerivAt (fun k : ℝ => ((k ^ 2 : ℝ) : ℂ)) ((2 * k : ℝ) : ℂ) k := by
    simpa using (hasDerivAt_pow 2 k).ofReal_comp
  have e : energyPhase c t = fun k : ℝ => Complex.exp (-(Complex.I * c * t) * ((k ^ 2 : ℝ) : ℂ)) := funext fun k => by
    rw [energyPhase]; congr 1; push_cast; ring
  rw [e]
  convert (h1.const_mul (-(Complex.I * c * t))).cexp using 1
  push_cast; ring

/-- One integration by parts over the energy. -/
lemma integral_energyPhase_parts {c t k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (hc : c ≠ 0) (ht : t ≠ 0) {a b b' : ℝ → ℂ}
    (hab : ∀ r ∈ Icc k₁ k₂, a r = r * b r) (hb : ∀ r ∈ Icc k₁ k₂, HasDerivAt b (b' r) r) (hb' : ContinuousOn b' (Icc k₁ k₂))
    (e₁ : b k₁ = 0) (e₂ : b k₂ = 0) :
    ∫ r in k₁..k₂, energyPhase c t r * a r = (2 * Complex.I * c * t)⁻¹ * ∫ r in k₁..k₂, energyPhase c t r * b' r := by
  have hz : 2 * Complex.I * c * t ≠ 0 := by
    have h1 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    simp [h1, h2]
  have cE : Continuous fun k : ℝ => -(2 * Complex.I * c * t) * k * energyPhase c t k := by
    have := continuous_energyPhase c t
    fun_prop
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := k₁) (b := k₂) (u := b) (v := energyPhase c t) (u' := b')
    (fun r hr => hb r (uIcc_of_le hk ▸ hr)) (fun r _ => hasDerivAt_energyPhase c t r) (hb'.intervalIntegrable_of_Icc hk)
    (cE.intervalIntegrable _ _)
  rw [e₁, e₂, zero_mul, zero_mul, sub_zero, zero_sub] at h1
  have h2 : ∫ r in k₁..k₂, energyPhase c t r * a r = -(2 * Complex.I * c * t)⁻¹ *
      ∫ r in k₁..k₂, b r * (-(2 * Complex.I * c * t) * r * energyPhase c t r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hk] at hr
    have h2 : -(2 * Complex.I * c * t)⁻¹ * (b r * (-(2 * Complex.I * c * t) * r * energyPhase c t r)) =
        (2 * Complex.I * c * t)⁻¹ * (2 * Complex.I * c * t) * (energyPhase c t r * (r * b r)) := by ring
    simp only [hab r hr]
    rw [h2, inv_mul_cancel₀ hz, one_mul]
  rw [h2, h1, neg_mul_neg]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => mul_comm _ _

/-- A continuous function that is zero outside a range is zero at its ends. -/
lemma eq_zero_at_ends {k₁ k₂ : ℝ} (h0 : 0 < k₁) (hk : k₁ ≤ k₂) {p : ℝ → ℂ} (hp : Continuous p) (hs : ∀ r, 0 < r → r ∉ Icc k₁ k₂ → p r = 0) :
    p k₁ = 0 ∧ p k₂ = 0 := by
  have key : ∀ (s : Set ℝ) (x : ℝ), x ∈ closure s → (∀ r ∈ s, 0 < r ∧ r ∉ Icc k₁ k₂) → p x = 0 := fun s x hx h =>
    (isClosed_singleton.preimage hp).closure_subset_iff.2 (fun r hr => hs r (h r hr).1 (h r hr).2) hx
  exact ⟨key (Ioo 0 k₁) k₁ (by rw [closure_Ioo h0.ne]; exact ⟨h0.le, le_rfl⟩) fun r hr => ⟨hr.1, fun h => absurd h.1 (not_le.2 hr.2)⟩,
    key (Ioi k₂) k₂ (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl) fun r hr => ⟨h0.trans_le (hk.trans (le_of_lt hr)), fun h => absurd h.2 (not_le.2 hr)⟩⟩

/-- Two integrations by parts along a ray. `p` is the amplitude with the phase of the place. -/
lemma norm_integral_ray_le {c t k₁ k₂ M : ℝ} (h0 : 0 < k₁) (hk : k₁ ≤ k₂) (hc : 0 < c) (ht : 0 < t) {p : ℝ → ℂ} (hp : ContDiff ℝ 2 p)
    (hs : ∀ r, 0 < r → r ∉ Icc k₁ k₂ → p r = 0) (b0 : ∀ r, ‖p r‖ ≤ M) (b1 : ∀ r, ‖deriv p r‖ ≤ M) (b2 : ∀ r, ‖deriv (deriv p) r‖ ≤ M) :
    ‖∫ r in k₁..k₂, energyPhase c t r * ((r : ℂ) ^ 2 * p r)‖ ≤ (1 + 1 / k₁ + 1 / k₁ ^ 2) * M * (k₂ - k₁) / (4 * c ^ 2 * t ^ 2) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (b0 0)
  have d1 : ∀ r, HasDerivAt p (deriv p r) r := fun r => (hp.differentiable (by simp) r).hasDerivAt
  have hp1 : ContDiff ℝ 1 (deriv p) := hp.deriv' (n := 1)
  have d2 : ∀ r, HasDerivAt (deriv p) (deriv (deriv p) r) r := fun r => (hp1.differentiable (by simp) r).hasDerivAt
  have c0 := hp.continuous
  have c1 := hp1.continuous
  have c2 : Continuous (deriv (deriv p)) := hp1.continuous_deriv le_rfl
  have hs1 : ∀ r, 0 < r → r ∉ Icc k₁ k₂ → deriv p r = 0 := fun r hr0 hr => by
    have h1 : p =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr, Ioi_mem_nhds hr0] with s hs' h0' using hs s h0' hs'
    rw [h1.deriv_eq, deriv_const]
  obtain ⟨z1, z2⟩ := eq_zero_at_ends h0 hk c0 hs
  obtain ⟨z3, z4⟩ := eq_zero_at_ends h0 hk c1 hs1
  have dr : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := fun r => Complex.ofRealCLM.hasDerivAt
  have cr : Continuous fun r : ℝ => (r : ℂ) := Complex.continuous_ofReal
  have hr0 : ∀ r ∈ Icc k₁ k₂, (r : ℂ) ≠ 0 := fun r hr => by exact_mod_cast (h0.trans_le hr.1).ne'
  -- the first
  rw [integral_energyPhase_parts hk hc.ne' ht.ne' (b := fun r => r * p r) (b' := fun r => p r + r * deriv p r) (fun r _ => by ring)
    (fun r _ => by have h1 := (dr r).mul (d1 r); rw [one_mul] at h1; exact h1) (c0.add (cr.mul c1)).continuousOn (by simp [z1]) (by simp [z2])]
  -- the second
  rw [integral_energyPhase_parts hk hc.ne' ht.ne' (b := fun r => (r : ℂ)⁻¹ * p r + deriv p r)
    (b' := fun r => -((r : ℂ) ^ 2)⁻¹ * p r + (r : ℂ)⁻¹ * deriv p r + deriv (deriv p) r) (fun r hr => by
      have := hr0 r hr
      field_simp) (fun r hr => by
      have h1 := ((dr r).inv (hr0 r hr)).mul (d1 r)
      simp only [neg_div, one_div] at h1
      exact h1.add (d2 r)) ?_ (by simp [z1, z3]) (by simp [z2, z4])]
  · have h2 : ‖∫ r in k₁..k₂, energyPhase c t r * (-((r : ℂ) ^ 2)⁻¹ * p r + (r : ℂ)⁻¹ * deriv p r + deriv (deriv p) r)‖ ≤
        (1 + 1 / k₁ + 1 / k₁ ^ 2) * M * |k₂ - k₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le hk] at hr
      have hr1 : 0 < r := h0.trans hr.1
      rw [norm_mul, norm_energyPhase, one_mul]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr1.le]
      have i1 : r⁻¹ ≤ k₁⁻¹ := inv_anti₀ h0 hr.1.le
      have i2 : (r ^ 2)⁻¹ ≤ (k₁ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le hr.1.le 2)
      calc (r ^ 2)⁻¹ * ‖p r‖ + r⁻¹ * ‖deriv p r‖ + ‖deriv (deriv p) r‖ ≤ (k₁ ^ 2)⁻¹ * M + k₁⁻¹ * M + M := by
            gcongr
            exacts [b0 r, b1 r, b2 r]
        _ = _ := by ring
    rw [abs_of_nonneg (sub_nonneg.2 hk)] at h2
    have h3 : ‖(2 * Complex.I * c * t : ℂ)⁻¹‖ = (2 * c * t)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc.le,
        Real.norm_of_nonneg ht.le]
      norm_num
    rw [norm_mul, norm_mul, h3]
    calc _ ≤ (2 * c * t)⁻¹ * ((2 * c * t)⁻¹ * ((1 + 1 / k₁ + 1 / k₁ ^ 2) * M * (k₂ - k₁))) := by gcongr
      _ = _ := by field_simp; ring
  · have i1 : ContinuousOn (fun r : ℝ => (r : ℂ)⁻¹) (Icc k₁ k₂) := cr.continuousOn.inv₀ hr0
    have i2 : ContinuousOn (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) (Icc k₁ k₂) := (cr.pow 2).continuousOn.inv₀ fun r hr => pow_ne_zero 2 (hr0 r hr)
    exact ((i2.neg.mul c0.continuousOn).add (i1.mul c1.continuousOn)).add c2.continuousOn

/-! ## B. All rays -/

/-- The phase of the place along a ray. -/
private lemma ray_phase {M : ℝ} {q : ℝ → ℂ} (hq : ContDiff ℝ 2 q) (b0 : ∀ r, ‖q r‖ ≤ M) (b1 : ∀ r, ‖deriv q r‖ ≤ M)
    (b2 : ∀ r, ‖deriv (deriv q) r‖ ≤ M) (ξ : ℝ) : ∃ p : ℝ → ℂ, (∀ r, p r = q r * Complex.exp (Complex.I * (r * ξ : ℝ))) ∧
      ContDiff ℝ 2 p ∧ (∀ r, ‖p r‖ ≤ M * (1 + |ξ|) ^ 2) ∧ (∀ r, ‖deriv p r‖ ≤ M * (1 + |ξ|) ^ 2) ∧
        ∀ r, ‖deriv (deriv p) r‖ ≤ M * (1 + |ξ|) ^ 2 := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (b0 0)
  have x0 := abs_nonneg ξ
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℂ, e = fun r : ℝ => Complex.exp (Complex.I * (r * ξ : ℝ)) := ⟨_, rfl⟩
  have ne : ∀ r, ‖e r‖ = 1 := fun r => by rw [he]; dsimp only; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have de : ∀ r, HasDerivAt e (Complex.I * ξ * e r) r := fun r => by
    rw [he]
    have h1 : HasDerivAt (fun r : ℝ => ((r * ξ : ℝ) : ℂ)) (ξ : ℂ) r := by simpa using ((hasDerivAt_id r).mul_const ξ).ofReal_comp
    convert (h1.const_mul Complex.I).cexp using 1; ring
  have ce : ContDiff ℝ 2 e := by
    rw [he]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))).cexp
  have d1 : ∀ r, HasDerivAt q (deriv q r) r := fun r => (hq.differentiable (by simp) r).hasDerivAt
  have hq1 : ContDiff ℝ 1 (deriv q) := hq.deriv' (n := 1)
  have d2 : ∀ r, HasDerivAt (deriv q) (deriv (deriv q) r) r := fun r => (hq1.differentiable (by simp) r).hasDerivAt
  have p1 : deriv (fun r => q r * e r) = fun r => (deriv q r + Complex.I * ξ * q r) * e r := funext fun r => by
    have h1 : HasDerivAt (fun r => q r * e r) _ r := (d1 r).mul (de r)
    rw [h1.deriv]; ring
  have p2 : ∀ r, deriv (deriv fun r => q r * e r) r =
      (deriv (deriv q) r + 2 * (Complex.I * ξ) * deriv q r + (Complex.I * ξ) ^ 2 * q r) * e r := fun r => by
    have h1 : HasDerivAt (fun r => (deriv q r + Complex.I * ξ * q r) * e r) _ r := ((d2 r).add ((d1 r).const_mul (Complex.I * ξ))).mul (de r)
    rw [p1, h1.deriv, Pi.add_apply]; ring
  have nI : ‖Complex.I * (ξ : ℂ)‖ = |ξ| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun r => q r * e r, fun r => by rw [he], hq.mul ce, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [norm_mul, ne, mul_one]
    exact (b0 r).trans (le_mul_of_one_le_right M0 (by nlinarith))
  · rw [p1]; dsimp only
    rw [norm_mul, ne, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, nI]
    calc _ ≤ M + |ξ| * M := by gcongr; exacts [b1 r, b0 r]
      _ ≤ _ := by nlinarith [mul_nonneg M0 x0, mul_nonneg M0 (sq_nonneg |ξ|)]
  · rw [p2, norm_mul, ne, mul_one]
    refine norm_add₃_le.trans ?_
    rw [norm_mul (_ ^ 2), norm_pow, norm_mul (2 * _), norm_mul 2, nI, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc _ ≤ M + 2 * |ξ| * M + |ξ| ^ 2 * M := by gcongr; exacts [b2 r, b1 r, b0 r]
      _ = _ := by ring

/-- The constant in the decay of a free packet. -/
noncomputable def decay (c k₁ k₂ : ℝ) : ℝ := Real.pi * (1 + 1 / k₁ + 1 / k₁ ^ 2) * (k₂ - k₁) / c ^ 2

namespace IsPacket

variable {k₁ k₂ c M : ℝ} {θ : Space3 → ℂ} (h : IsPacket k₁ k₂ θ)
include h

lemma decay_nonneg : 0 ≤ decay c k₁ k₂ := by
  have := h.pos
  have h2 := sub_nonneg.2 h.le
  unfold decay; positivity

/-- The free packet, one ray after the other. -/
lemma freePacket_rays (c t : ℝ) (x : Space3) : freePacket θ c t x = ∫ n : Direction, (∫ r in k₁..k₂, energyPhase c t r *
    ((r : ℂ) ^ 2 * (θ (r • (n : Space3)) * Complex.exp (Complex.I * (r * inner ℝ (n : Space3) x : ℝ))))) ∂solidAngle := by
  have cw : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ)) := by fun_prop
  have hi : Integrable fun K => energyPhase c t ‖K‖ * (θ K * Complex.exp (Complex.I * (inner ℝ K x : ℝ))) :=
    h.integrable_phase cw.continuousOn
  rw [freePacket, superpose, integral_space_eq hi]
  -- only the range counts
  have e1 : ∀ r ∈ Ioi (0 : ℝ), r ∉ Ioc k₁ k₂ → r ^ 2 • ∫ n : Direction, energyPhase c t ‖r • (n : Space3)‖ *
      (θ (r • (n : Space3)) * Complex.exp (Complex.I * (inner ℝ (r • (n : Space3)) x : ℝ))) ∂solidAngle = 0 := fun r hr hr' => by
    have h1 : ∀ n : Direction, θ (r • (n : Space3)) = 0 := fun n => by
      have cr : Continuous fun r : ℝ => θ (r • (n : Space3)) := h.continuous.comp (continuous_id.smul continuous_const)
      have hz : ∀ r, 0 < r → r ∉ Icc k₁ k₂ → θ (r • (n : Space3)) = 0 := fun r hr hn => h.range _ fun hs => hn (by
        have h5 : ‖r • (n : Space3)‖ ∈ Icc k₁ k₂ := hs
        rwa [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr.le] at h5)
      by_cases h2 : r ∈ Icc k₁ k₂
      · rw [show r = k₁ from le_antisymm (not_lt.1 fun h4 => hr' ⟨h4, h2.2⟩) h2.1]
        exact (eq_zero_at_ends h.pos h.le cr hz).1
      · exact hz r hr h2
    simp only [h1, zero_mul, mul_zero, integral_zero, smul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (show Ioc k₁ k₂ ⊆ Ioi 0 from fun r hr => h.pos.trans hr.1)
    fun r hr => e1 r hr.1 hr.2]
  -- swap
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Direction → ℂ, F = fun (r : ℝ) (n : Direction) => energyPhase c t r *
    ((r : ℂ) ^ 2 * (θ (r • (n : Space3)) * Complex.exp (Complex.I * (r * inner ℝ (n : Space3) x : ℝ)))) := ⟨_, rfl⟩
  have cF : Continuous (Function.uncurry F) := by
    rw [hF]
    have h1 := (continuous_energyPhase c t).comp (continuous_fst (X := ℝ) (Y := Direction))
    have h2 : Continuous fun y : ℝ × Direction => θ (y.1 • (y.2 : Space3)) :=
      h.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    have h3 : Continuous fun y : ℝ × Direction => Complex.exp (Complex.I * (y.1 * inner ℝ (y.2 : Space3) x : ℝ)) := by fun_prop
    have h4 : Continuous fun y : ℝ × Direction => ((y.1 : ℂ)) ^ 2 := by fun_prop
    exact h1.mul (h4.mul (h2.mul h3))
  have iF : Integrable (Function.uncurry F) ((volume.restrict (Ioc k₁ k₂)).prod solidAngle) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := k₁) (b := k₂)).prod (isCompact_univ (X := Direction)) |>.exists_bound_of_continuousOn cF.continuousOn
    have : IsFiniteMeasure (volume.restrict (Ioc k₁ k₂)) := ⟨by simp⟩
    refine Integrable.of_bound cF.aestronglyMeasurable B ?_
    have h1 : ∀ᵐ y ∂((volume.restrict (Ioc k₁ k₂)).prod solidAngle), y.1 ∈ Ioc k₁ k₂ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with y hy using hB y ⟨Ioc_subset_Icc_self hy, mem_univ _⟩
  have e2 : ∫ r in Ioc k₁ k₂, r ^ 2 • ∫ n : Direction, energyPhase c t ‖r • (n : Space3)‖ *
      (θ (r • (n : Space3)) * Complex.exp (Complex.I * (inner ℝ (r • (n : Space3)) x : ℝ))) ∂solidAngle =
      ∫ r in Ioc k₁ k₂, ∫ n : Direction, F r n ∂solidAngle := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr0 := h.pos.trans hr.1
    beta_reduce
    rw [← integral_smul, hF]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    beta_reduce
    rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hr0.le, inner_smul_left, conj_trivial, Complex.real_smul]
    push_cast; ring
  rw [e2, integral_integral_swap iF]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  beta_reduce
  rw [intervalIntegral.integral_of_le h.le, hF]

/-- **A free packet without slow atoms leaves every place at least as fast as `1/t²`.** -/
theorem norm_freePacket_le (hc : 0 < c) (hθ : RayBounds M θ) {t : ℝ} (ht : 0 < t) (x : Space3) :
    ‖freePacket θ c t x‖ ≤ decay c k₁ k₂ * M * ((1 + ‖x‖) ^ 2 / t ^ 2) := by
  have hπ := Real.pi_pos
  have k0 := h.pos
  have hl := sub_nonneg.2 h.le
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hθ.size 0)
  rw [h.freePacket_rays]
  refine (norm_integral_le_of_norm_le_const (C := (1 + 1 / k₁ + 1 / k₁ ^ 2) * (M * (1 + ‖x‖) ^ 2) * (k₂ - k₁) / (4 * c ^ 2 * t ^ 2))
    (ae_of_all _ fun n => ?_)).trans (le_of_eq ?_)
  · obtain ⟨p, hp, sp, b0, b1, b2⟩ := ray_phase (hθ.smooth n) (fun r => hθ.size _) (hθ.slope n) (hθ.slope₂ n) (inner ℝ (n : Space3) x)
    have hξ : M * (1 + |inner ℝ (n : Space3) x|) ^ 2 ≤ M * (1 + ‖x‖) ^ 2 := by
      have h1 := abs_real_inner_le_norm (n : Space3) x
      rw [norm_direction, one_mul] at h1
      gcongr
    have hz : ∀ r, 0 < r → r ∉ Icc k₁ k₂ → p r = 0 := fun r h1 hr => by
      rw [hp, h.range _ fun hs => hr (by
        have h5 : ‖r • (n : Space3)‖ ∈ Icc k₁ k₂ := hs
        rwa [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg h1.le] at h5), zero_mul]
    simp only [← hp]
    exact norm_integral_ray_le k0 h.le hc ht sp hz (fun r => (b0 r).trans hξ) (fun r => (b1 r).trans hξ) fun r => (b2 r).trans hξ
  · rw [solidAngle_univ, decay]
    field_simp

/-- The amplitude of the slope of the packet along an axis. -/
lemma axis_mul (i : Fin 3) : IsPacket k₁ k₂ fun K => Complex.I * (K i : ℝ) * θ K :=
  ⟨h.pos, h.le, (by fun_prop : Continuous fun K : Space3 => Complex.I * ((K i : ℝ) : ℂ)).mul h.continuous, fun K hK => by rw [h.range K hK, mul_zero]⟩

lemma axis_bounds (hθ : RayBounds M θ) (i : Fin 3) : RayBounds ((k₂ + 2) * M) fun K => Complex.I * (K i : ℝ) * θ K := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hθ.size 0)
  have k0 := h.pos.le.trans h.le
  have hi : ∀ n : Direction, |(n : Space3) i| ≤ 1 := fun n => by
    have h1 := PiLp.norm_apply_le (n : Space3) i
    rwa [norm_direction, Real.norm_eq_abs] at h1
  have far : ∀ K : Space3, k₂ < ‖K‖ → θ K = 0 := fun K hK => h.range K fun hs => absurd hs.2 (not_le.2 hK)
  have nn : ∀ (n : Direction) (r : ℝ), ‖r • (n : Space3)‖ = |r| := fun n r => by rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs]
  have key : ∀ n : Direction, ∃ q : ℝ → ℂ, (q = fun r : ℝ => θ (r • (n : Space3))) ∧ (∀ r, HasDerivAt q (deriv q r) r) ∧
      (∀ r, HasDerivAt (deriv q) (deriv (deriv q) r) r) ∧ (∀ r, k₂ < |r| → deriv q r = 0) ∧ ∀ r, k₂ < |r| → deriv (deriv q) r = 0 := fun n => by
    obtain ⟨q, hq⟩ : ∃ q : ℝ → ℂ, q = fun r : ℝ => θ (r • (n : Space3)) := ⟨_, rfl⟩
    have sq : ContDiff ℝ 2 q := hq ▸ hθ.smooth n
    have sq1 : ContDiff ℝ 1 (deriv q) := sq.deriv' (n := 1)
    have ho : IsOpen {r : ℝ | k₂ < |r|} := isOpen_lt continuous_const continuous_abs
    have z : ∀ {f : ℝ → ℂ}, (∀ r, k₂ < |r| → f r = 0) → ∀ r, k₂ < |r| → deriv f r = 0 := fun {f} hf r hr => by
      have h1 : f =ᶠ[𝓝 r] fun _ => 0 := by filter_upwards [ho.mem_nhds hr] with s hs using hf s hs
      rw [h1.deriv_eq, deriv_const]
    have z0 : ∀ r, k₂ < |r| → q r = 0 := fun r hr => by rw [hq]; exact far _ (by rwa [nn])
    exact ⟨q, hq, fun r => (sq.differentiable (by simp) r).hasDerivAt, fun r => (sq1.differentiable (by simp) r).hasDerivAt, z z0, z (z z0)⟩
  have dl : ∀ (a : ℂ) (r : ℝ), HasDerivAt (fun r : ℝ => a * r) a r := fun a r => by simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul a
  have small : ∀ {f : ℝ → ℂ} {B : ℝ}, 0 ≤ B → (∀ r, ‖f r‖ ≤ B) → (∀ r, k₂ < |r| → f r = 0) → ∀ (a : ℂ), ‖a‖ ≤ 1 → ∀ r : ℝ, ‖a * r * f r‖ ≤ k₂ * B :=
    fun {f B} B0 hf hz a ha r => by
      by_cases hr : k₂ < |r|
      · rw [hz r hr, mul_zero, norm_zero]; positivity
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ 1 * k₂ * B := by gcongr; exacts [not_lt.1 hr, hf r]
          _ = _ := by ring
  have na : ∀ n : Direction, ‖Complex.I * (((n : Space3) i : ℝ) : ℂ)‖ ≤ 1 := fun n => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hi n
  have fe : ∀ n : Direction, (fun r : ℝ => Complex.I * (((r • (n : Space3)) i : ℝ) : ℂ) * θ (r • (n : Space3))) =
      fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * θ (r • (n : Space3)) := fun n => funext fun r => by
    rw [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  have d1 : ∀ n : Direction, deriv (fun r : ℝ => Complex.I * (((r • (n : Space3)) i : ℝ) : ℂ) * θ (r • (n : Space3))) =
      fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * θ (r • (n : Space3)) +
        Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * deriv (fun r : ℝ => θ (r • (n : Space3))) r := fun n => funext fun r => by
    obtain ⟨q, hq, h1, -, -, -⟩ := key n
    rw [fe, ← hq]
    have h2 : HasDerivAt (fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * q r) _ r := (dl _ r).mul (h1 r)
    rw [show (fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * θ (r • (n : Space3))) =
      fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * q r by rw [hq], h2.deriv, hq]
  refine ⟨fun n => ?_, fun K => ?_, fun n r => ?_, fun n r => ?_⟩
  · rw [fe]
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).mul (hθ.smooth n)
  · by_cases hK : k₂ < ‖K‖
    · rw [far K hK, mul_zero, norm_zero]; positivity
    · have h1 := PiLp.norm_apply_le K i
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      calc _ ≤ k₂ * M := by gcongr; exacts [h1.trans (not_lt.1 hK), hθ.size K]
        _ ≤ _ := by nlinarith
  · obtain ⟨q, hq, -, -, z1, -⟩ := key n
    rw [d1, ← hq]
    have h2 := small M0 (fun r => by rw [hq]; exact hθ.slope n r) z1 _ (na n) r
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖Complex.I * (((n : Space3) i : ℝ) : ℂ) * θ (r • (n : Space3))‖ ≤ 1 * M := by
      rw [norm_mul]; gcongr; exacts [na n, hθ.size _]
    linarith
  · obtain ⟨q, hq, h1, h2, z1, z2⟩ := key n
    have h3 := small M0 (fun r => by rw [hq]; exact hθ.slope₂ n r) z2 _ (na n) r
    have h4 : ‖Complex.I * (((n : Space3) i : ℝ) : ℂ) * deriv q r‖ ≤ 1 * M := by
      rw [norm_mul]; gcongr; exacts [na n, hq ▸ hθ.slope n r]
    have h5 : HasDerivAt (fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * q r + Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * deriv q r) _ r :=
      ((h1 r).const_mul _).add ((dl _ r).mul (h2 r))
    rw [d1, ← hq, show (fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * θ (r • (n : Space3)) + Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * deriv q r) =
      fun r : ℝ => Complex.I * (((n : Space3) i : ℝ) : ℂ) * q r + Complex.I * (((n : Space3) i : ℝ) : ℂ) * r * deriv q r by rw [hq], h5.deriv]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    linarith

end IsPacket

end PhyslibColdAtoms.Scattering
