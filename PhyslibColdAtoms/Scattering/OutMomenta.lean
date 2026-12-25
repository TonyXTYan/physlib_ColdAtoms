/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollidingPacket
import PhyslibColdAtoms.Scattering.RadialFar

/-!
# The momenta of two atoms after a collision

## Overview

Long after the collision the packet is again a free one, with new momentum amplitudes: those of the beam
plus those of the scattered atoms,
`φ_out(K) = φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.
This is the scattering operator, computed from the stationary amplitude `f` with all partial waves. It
holds in every direction, also in those of the beam, where the two parts interfere.

## Key results

* `LongTail.scatteredMomenta`, `LongTail.outMomenta` : the amplitudes after the collision;
  `LongTail.isPacket_outMomenta` : they are a packet with the same energies.
* `LongTail.tendsto_scattered_free` : the packet of outgoing waves becomes a free packet.
* `LongTail.packet_out` : **after the collision the exact packet is the free one with the amplitudes
  `φ_out`**, `∫ |Ψ - Ψ_free[φ_out]|² → 0` beyond the core.

* `LongTail.packet_in_every_cone` : **where the atoms are found, in any direction**, the beam included.

## Hypotheses

Those of `PacketParts`. The packet is zero in the core (`LongTail.wholePacket`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter TimeOfFlight
open scoped Topology

/-! ## A. The amplitudes after the collision -/

lemma IsPacket.mono {k₁ k₂ k₁' k₂' : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (h0 : 0 < k₁') (h1 : k₁' ≤ k₁)
    (h2 : k₂ ≤ k₂') : IsPacket k₁' k₂' φ :=
  ⟨h0, h1.trans (h.le.trans h2), h.continuous, fun K hK => h.range K fun hs =>
    hK ⟨h1.trans hs.1, hs.2.trans h2⟩⟩

namespace LongTail

/-- **The momentum amplitudes of the scattered atoms**:
`(i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`. -/
noncomputable def scatteredMomenta (L : LongTail) (φ : Space3 → ℂ) (K : Space3) : ℂ :=
  Complex.I * ‖K‖ / (2 * Real.pi) *
    ∫ e : Direction, φ (‖K‖ • (e : Space3)) * L.ampAt ‖K‖ e K ∂solidAngle

/-- **The momentum amplitudes after the collision**: the beam and the scattered atoms. -/
noncomputable def outMomenta (L : LongTail) (φ : Space3 → ℂ) (K : Space3) : ℂ :=
  φ K + L.scatteredMomenta φ K

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}

/-- On the sphere `|K| = k` they are the amplitude `f`, summed over the directions of the beam. -/
lemma scatteredMomenta_smul (φ : Space3 → ℂ) (n : Direction) {k : ℝ} (hk : 0 < k) :
    L.scatteredMomenta φ (k • (n : Space3)) =
      Complex.I * k / (2 * Real.pi) * ∫ e : Direction, φ (k • (e : Space3)) * L.fullAmplitude k e n ∂solidAngle := by
  rw [scatteredMomenta, norm_ray hk]
  simp only [ampAt_smul _ _ n hk]

lemma scatteredMomenta_ray (φ : Space3 → ℂ) (n : Direction) {k : ℝ} (hk : 0 < k) :
    L.scatteredMomenta φ (k • (n : Space3)) = Complex.I / (2 * Real.pi * k) * L.haloAmplitude φ n k := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [scatteredMomenta_smul φ n hk, haloAmplitude, ← mul_assoc]
  congr 1
  push_cast
  field_simp

variable (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ)
include h

lemma scatteredMomenta_eq_zero {K : Space3} (hK : K ∉ shell k₁ k₂) : L.scatteredMomenta φ K = 0 := by
  have e : ∀ e : Direction, φ (‖K‖ • (e : Space3)) = 0 := fun e => h.range _ fun hs => hK (by
    have h1 : ‖‖K‖ • (e : Space3)‖ = ‖K‖ := by rw [norm_smul, norm_direction, mul_one, norm_norm]
    change ‖K‖ ∈ Icc k₁ k₂
    rw [← h1]; exact hs)
  simp only [scatteredMomenta, e, zero_mul, integral_zero, mul_zero]

include hR hD

private lemma continuousOn_scatteredMomenta : ContinuousOn (L.scatteredMomenta φ) (shell k₁ k₂) := by
  obtain ⟨H, hH0, hH⟩ := exists_range_bound hR hD h.pos h.le
  obtain ⟨F, hF⟩ := (isCompact_shell k₁ k₂).exists_bound_of_continuousOn h.continuous.continuousOn
  have cA := continuousOn_ampAt hR hD h.pos h.le
  have hne : ∀ K ∈ shell k₁ k₂, K ≠ 0 := fun K hK => norm_ne_zero_iff.1 (h.pos.trans_le hK.1).ne'
  have hs : ∀ K ∈ shell k₁ k₂, ∀ e : Direction, ‖K‖ • (e : Space3) ∈ shell k₁ k₂ := fun K hK e => by
    have h1 : ‖‖K‖ • (e : Space3)‖ = ‖K‖ := by rw [norm_smul, norm_direction, mul_one, norm_norm]
    change ‖‖K‖ • (e : Space3)‖ ∈ Icc k₁ k₂
    rw [h1]; exact hK
  have e1 : ∀ K ∈ shell k₁ k₂, ∀ e : Direction, L.ampAt ‖‖K‖ • (e : Space3)‖
      (‖‖K‖ • (e : Space3)‖⁻¹ • ‖K‖ • (e : Space3)) K = L.ampAt ‖K‖ e K := fun K hK e => by
    have hk := h.pos.trans_le hK.1
    rw [unit_ray hk, norm_ray hk]
  refine ContinuousOn.mul (by fun_prop : Continuous fun K : Space3 => Complex.I * (‖K‖ : ℂ) / (2 * Real.pi)).continuousOn ?_
  refine continuousOn_of_dominated (bound := fun _ => F * H) (fun K hK => ?_) (fun K hK => ae_of_all _ fun e => ?_)
    (integrable_const _) (ae_of_all _ fun e => ?_)
  · have c1 : Continuous fun e : Direction => L.ampAt ‖‖K‖ • (e : Space3)‖
        (‖‖K‖ • (e : Space3)‖⁻¹ • ‖K‖ • (e : Space3)) K :=
      ContinuousOn.comp_continuous (g := fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
        (f := fun e : Direction => (‖K‖ • (e : Space3), K)) cA
        ((continuous_subtype_val.const_smul ‖K‖).prodMk continuous_const) fun e => ⟨hs K hK e, hne K hK⟩
    have c2 : Continuous fun e : Direction => φ (‖K‖ • (e : Space3)) :=
      h.continuous.comp (continuous_subtype_val.const_smul ‖K‖)
    exact (c2.mul (c1.congr fun e => e1 K hK e)).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hF _ (hs K hK e)) (hH ‖K‖ hK e (norm_direction e) K).1 (norm_nonneg _)
      ((norm_nonneg _).trans (hF _ (hs K hK e)))
  · have c1 : ContinuousOn (fun K : Space3 => L.ampAt ‖‖K‖ • (e : Space3)‖
        (‖‖K‖ • (e : Space3)‖⁻¹ • ‖K‖ • (e : Space3)) K) (shell k₁ k₂) :=
      ContinuousOn.comp (g := fun y : Space3 × Space3 => L.ampAt ‖y.1‖ (‖y.1‖⁻¹ • y.1) y.2)
        (f := fun K : Space3 => (‖K‖ • (e : Space3), K)) cA
        (by fun_prop : Continuous fun K : Space3 => (‖K‖ • (e : Space3), K)).continuousOn
        fun K hK => ⟨hs K hK e, hne K hK⟩
    have c2 : Continuous fun K : Space3 => φ (‖K‖ • (e : Space3)) :=
      h.continuous.comp (by fun_prop : Continuous fun K : Space3 => ‖K‖ • (e : Space3))
    exact c2.continuousOn.mul (c1.congr fun K hK => (e1 K hK e).symm)

/-- The scattered atoms are a packet with the energies of the beam. -/
theorem isPacket_scatteredMomenta : IsPacket k₁ k₂ (L.scatteredMomenta φ) := by
  refine ⟨h.pos, h.le, ?_, fun K hK => scatteredMomenta_eq_zero h hK⟩
  have hp := h.pos
  have hl := h.le
  have h' := h.mono (k₁' := k₁ / 2) (k₂' := k₂ + 1) (by linarith) (by linarith) (by linarith)
  have c1 := continuousOn_scatteredMomenta hR hD h'
  refine continuous_iff_continuousAt.2 fun K => ?_
  by_cases hK : K ∈ shell k₁ k₂
  · refine c1.continuousAt ?_
    have ho : IsOpen {K : Space3 | ‖K‖ ∈ Ioo (k₁ / 2) (k₂ + 1)} := isOpen_Ioo.preimage continuous_norm
    exact mem_of_superset (ho.mem_nhds ⟨by linarith [hK.1], by linarith [hK.2]⟩) fun K hK => Ioo_subset_Icc_self hK
  · have h1 : L.scatteredMomenta φ =ᶠ[𝓝 K] fun _ => 0 := by
      filter_upwards [(isClosed_shell k₁ k₂).isOpen_compl.mem_nhds hK] with K' hK'
      exact scatteredMomenta_eq_zero h hK'
    exact continuousAt_const.congr h1.symm

/-- **The atoms after the collision are a packet with the energies of the beam.** -/
theorem isPacket_outMomenta : IsPacket k₁ k₂ (L.outMomenta φ) := by
  have h1 := isPacket_scatteredMomenta hR hD h
  exact ⟨h.pos, h.le, h.continuous.add h1.continuous, fun K hK => by
    rw [outMomenta, h.range K hK, h1.range K hK, add_zero]⟩

/-! ## B. The outgoing waves become a free packet -/

/-- The free packet after a long flight. -/
noncomputable def farPacket (c : ℝ) (θ : Space3 → ℂ) (t : ℝ) (x : Space3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℝ) * farWave (2 * c) 1 (fun w => θ ((2 * Real.pi) • w)) x t

omit h hR hD in
/-- The far packet in the direction `n` at the distance `r` is the one on a line, divided by `r`. -/
private lemma farPacket_ray (hc : 0 < c) (h : IsPacket k₁ k₂ φ) (n : Direction) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    farPacket c (L.scatteredMomenta φ) t (r • (n : Space3)) =
      lineFar c k₁ k₂ (L.haloAmplitude φ n) t r / r := by
  have hπ := Real.pi_pos
  have hc2 : 0 < 2 * c := by positivity
  have hL := reach_pos hc2 one_pos ht
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * Real.pi * ((reach (2 * c) 1 t)⁻¹ * r) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk' : k = r / (2 * c * t) := by rw [hk, reach]; field_simp
  have e1 : (2 * Real.pi) • (reach (2 * c) 1 t)⁻¹ • r • (n : Space3) = k • (n : Space3) := by
    rw [smul_smul, smul_smul, hk]; congr 1; ring
  have e2 : chirp (reach (2 * c) 1 t) (r • (n : Space3)) = chirp (reach (2 * c) 1 t) r := by
    rw [chirp, chirp, norm_ray hr, Real.norm_of_nonneg hr.le]
  have e3 : lineSpectrum k₁ k₂ (L.haloAmplitude φ n) ((reach (2 * c) 1 t)⁻¹ • r) = L.haloAmplitude φ n k := by
    rw [lineSpectrum, smul_eq_mul, ← hk]
    by_cases hm : k ∈ Icc k₁ k₂
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      have e4 : ∀ e : Direction, φ (k • (e : Space3)) = 0 := fun e => h.range _ fun hs => hm (by
        have h5 : ‖k • (e : Space3)‖ ∈ Icc k₁ k₂ := hs
        rwa [norm_ray hk0] at h5)
      simp only [haloAmplitude, e4, zero_mul, integral_zero, mul_zero]
  have hb : ((1 : ℝ) / (2 * Real.pi * Complex.I * (2 * c : ℝ) * t) : ℂ) ≠ 0 := by
    have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have h2 : ((2 * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc2.ne'
    have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [h1, h3, hc.ne', Complex.I_ne_zero]
  have e5 : spreadFactor Space3 (2 * c) 1 t =
      spreadFactor ℝ (2 * c) 1 t * ((1 : ℝ) / (2 * Real.pi * Complex.I * (2 * c : ℝ) * t) : ℂ) := by
    rw [spreadFactor, spreadFactor, finrank_euclideanSpace_fin, Module.finrank_self,
      show (((3 : ℕ) : ℂ) / 2) = ((1 : ℕ) : ℂ) / 2 + 1 by push_cast; norm_num, Complex.cpow_add _ _ hb, Complex.cpow_one]
  rw [farPacket, farWave, e1, scatteredMomenta_ray φ n hk0, lineFar, farWave, e2, e3, e5, hk']
  have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h4 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp

lemma aestronglyMeasurable_scatteredPacket (t : ℝ) :
    AEStronglyMeasurable (L.scatteredPacket φ c t) (volume : Measure Space3) := by
  have h1 : (volume : Measure Space3).restrict {x | x ≠ 0} = volume :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (measure_singleton (0 : Space3)))
  rw [← h1]
  exact (continuousOn_scatteredPacket hR hD h t).aestronglyMeasurable isOpen_ne.measurableSet

omit hR hD h in
lemma spectrum_facts (h : IsPacket k₁ k₂ φ) : Integrable (fun w : Space3 => φ ((2 * Real.pi) • w)) ∧
    MemLp (fun w : Space3 => φ ((2 * Real.pi) • w)) 2 := by
  have hπ := Real.pi_pos
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨(integrable_comp_smul_iff volume φ hne).2 h.integrable, ?_⟩
  refine Continuous.memLp_of_hasCompactSupport (h.continuous.comp (continuous_const_smul _)) ?_
  exact (HasCompactSupport.intro (isCompact_shell k₁ k₂) h.range).comp_smul hne

omit hR hD h in
lemma memLp_farPacket (h : IsPacket k₁ k₂ φ) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    MemLp (farPacket c φ t) 2 :=
  (memLp_farWave (by positivity) one_pos ht (spectrum_facts h).2).const_mul _

omit hR hD h in
lemma memLp_freePacket (h : IsPacket k₁ k₂ φ) (t : ℝ) : MemLp (freePacket φ c t) 2 := by
  obtain ⟨h1, h2⟩ := spectrum_facts h
  have h3 := (memLp_wave (ħ := 2 * c) (m := 1) h1 h2 t).const_mul (((2 * Real.pi) ^ 3 : ℝ) : ℂ)
  refine h3.congr_norm (h.continuous_freePacket t).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [IsPacket.freePacket_eq, Complex.real_smul]

omit hR hD h in
/-- A free packet after a long flight. -/
lemma tendsto_farPacket (h : IsPacket k₁ k₂ φ) (hc : 0 < c) :
    Tendsto (fun t => ∫ x, ‖freePacket φ c t x - farPacket c φ t x‖ ^ 2) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := spectrum_facts h
  have h3 := (tendsto_farWave (ħ := 2 * c) (m := 1) (by positivity) one_pos h1 h2).const_mul (((2 * Real.pi) ^ 3) ^ 2)
  rw [mul_zero] at h3
  refine h3.congr fun t => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [IsPacket.freePacket_eq, farPacket, Complex.real_smul, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  ring

/-- The scattered packet after a long flight. -/
private lemma scattered_far (hc : 0 < c) :
    (∀ t, 0 < t → Integrable fun x => ‖L.scatteredPacket φ c t x - farPacket c (L.scatteredMomenta φ) t x‖ ^ 2) ∧
      Tendsto (fun t => ∫ x, ‖L.scatteredPacket φ c t x - farPacket c (L.scatteredMomenta φ) t x‖ ^ 2) atTop (𝓝 0) := by
  have hχ := isPacket_scatteredMomenta hR hD h
  obtain ⟨cA, M, hM0, hM⟩ := haloAmplitude_facts hR hD h
  -- along a ray
  have ray : ∀ {t : ℝ}, 0 < t → ∀ n : Direction, ∀ r ∈ Ioi (0 : ℝ),
      r ^ 2 * ‖L.scatteredPacket φ c t (r • (n : Space3)) - farPacket c (L.scatteredMomenta φ) t (r • (n : Space3))‖ ^ 2 =
        ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r - lineFar c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2 := fun {t} ht n r hr => by
    have hr0 : 0 < r := hr
    rw [scatteredPacket_ray hR hD h n hr0, farPacket_ray hc h n ht hr0, ← sub_div, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    field_simp
  have hB : ∀ {t : ℝ}, 0 < t → ∀ n : Direction, ∫ r in Ioi (0 : ℝ),
      ‖outPacket c k₁ k₂ (L.haloAmplitude φ n) t r - lineFar c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2 ≤
        8 * Real.pi * (M ^ 2 * (k₂ - k₁)) := fun {t} ht n => by
    obtain ⟨i1, b1⟩ := lineFar_facts hc h.le (cA n) (hM n) ht
    exact (setIntegral_le_integral i1 (ae_of_all _ fun r => sq_nonneg _)).trans b1
  have key : ∀ {t : ℝ}, 0 < t → _ := fun {t} ht => integral_rays
    (F := fun x => ‖L.scatteredPacket φ c t x - farPacket c (L.scatteredMomenta φ) t x‖ ^ 2) (fun x => sq_nonneg _)
    (((aestronglyMeasurable_scatteredPacket hR hD h t).sub (memLp_farPacket hχ hc ht).aestronglyMeasurable).norm.pow 2)
    (fun n => ((lineFar_facts hc h.le (cA n) (hM n) ht).1.integrableOn).congr_fun (fun r hr => (ray ht n r hr).symm)
      measurableSet_Ioi) (B := 8 * Real.pi * (M ^ 2 * (k₂ - k₁)))
    (fun n => by rw [setIntegral_congr_fun measurableSet_Ioi (ray ht n)]; exact hB ht n)
  refine ⟨fun t ht => (key ht).1, ?_⟩
  have h0 : ∫ _n : Direction, (0 : ℝ) ∂solidAngle = 0 := integral_zero _ _
  rw [← h0]
  have h1 : Tendsto (fun t => ∫ n : Direction, (∫ r in Ioi (0 : ℝ), r ^ 2 *
      ‖L.scatteredPacket φ c t (r • (n : Space3)) - farPacket c (L.scatteredMomenta φ) t (r • (n : Space3))‖ ^ 2) ∂solidAngle)
      atTop (𝓝 (∫ _n : Direction, (0 : ℝ) ∂solidAngle)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 8 * Real.pi * (M ^ 2 * (k₂ - k₁))) ?_ ?_
      (integrable_const _) (ae_of_all _ fun n => ?_)
    · filter_upwards [eventually_gt_atTop 0] with t ht using (key ht).2.1
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine ae_of_all _ fun n => ?_
      rw [setIntegral_congr_fun measurableSet_Ioi (ray ht n), Real.norm_of_nonneg (integral_nonneg fun r => sq_nonneg _)]
      exact hB ht n
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_lineFar hc h.le (cA n)) ?_ ?_
      · exact Eventually.of_forall fun t => integral_nonneg fun r => by positivity
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [setIntegral_congr_fun measurableSet_Ioi (ray ht n)]
        exact setIntegral_le_integral (lineFar_facts hc h.le (cA n) (hM n) ht).1 (ae_of_all _ fun r => sq_nonneg _)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using (key ht).2.2.symm

lemma memLp_scatteredPacket (hc : 0 < c) {t : ℝ} (ht : 0 < t) : MemLp (L.scatteredPacket φ c t) 2 := by
  have m1 := memLp_farPacket (isPacket_scatteredMomenta hR hD h) hc ht
  have m2 := (memLp_two_iff_integrable_sq_norm ((aestronglyMeasurable_scatteredPacket (c := c) hR hD h t).sub
    m1.aestronglyMeasurable)).2 ((scattered_far hR hD h hc).1 t ht)
  exact (m2.add m1).ae_eq (ae_of_all _ fun x => by simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel])

/-- **The packet of outgoing waves becomes a free packet** with the amplitudes `scatteredMomenta`. -/
theorem tendsto_scattered_free (hc : 0 < c) :
    Tendsto (fun t => ∫ x, ‖L.scatteredPacket φ c t x - freePacket (L.scatteredMomenta φ) c t x‖ ^ 2) atTop (𝓝 0) := by
  have hχ := isPacket_scatteredMomenta hR hD h
  have h1 := tendsto_sq_add (T := atTop)
    (f := fun t x => L.scatteredPacket φ c t x - farPacket c (L.scatteredMomenta φ) t x)
    (g := fun t x => farPacket c (L.scatteredMomenta φ) t x - freePacket (L.scatteredMomenta φ) c t x)
    (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (memLp_scatteredPacket hR hD h hc ht).sub (memLp_farPacket hχ hc ht))
    (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (memLp_farPacket hχ hc ht).sub (memLp_freePacket hχ t))
    (scattered_far hR hD h hc).2
    ((tendsto_farPacket hχ hc).congr fun t => by simp only [norm_sub_rev])
  simpa only [sub_add_sub_cancel] using h1

/-! ## C. The exact packet after the collision -/

/-- The exact packet in all of space, with nothing in the core. -/
noncomputable def wholePacket (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ) : Space3 → ℂ :=
  {x : Space3 | L.core < ‖x‖}.indicator (L.packet φ c t)

omit hR hD in
lemma freePacket_outMomenta {χ : Space3 → ℂ} (h' : IsPacket k₁ k₂ χ) (t : ℝ) (x : Space3) :
    freePacket (fun K => φ K + χ K) c t x = freePacket φ c t x + freePacket χ c t x := by
  have c1 : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))) (shell k₁ k₂) :=
    (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))).continuousOn
  rw [freePacket, freePacket, freePacket, superpose, superpose, superpose,
    ← integral_add (h.integrable_phase c1) (h'.integrable_phase c1)]
  exact integral_congr_ae (ae_of_all _ fun K => by ring)

omit hR hD in
/-- A free packet is outside the core long before and long after. -/
lemma tendsto_freePacket_core {T : Filter ℝ} [T.IsCountablyGenerated] (hT : T ≤ cocompact ℝ) (hc : c ≠ 0) (a : ℝ) :
    Tendsto (fun t => ∫ x in {x : Space3 | a < ‖x‖}ᶜ, ‖freePacket φ c t x‖ ^ 2) T (𝓝 0) := by
  have hb : ({x : Space3 | a < ‖x‖}ᶜ : Set Space3) = Metric.closedBall 0 a := by
    ext x; simp
  have hfin : volume (Metric.closedBall (0 : Space3) a) < ⊤ := measure_closedBall_lt_top
  have h0 : ∫ _x in Metric.closedBall (0 : Space3) a, (0 : ℝ) = 0 := integral_zero _ _
  rw [hb, ← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 * ∫ K, ‖φ K‖) ^ 2)
    (Eventually.of_forall fun t => ((h.continuous_freePacket t).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun x => ?_) (integrableOn_const hfin.ne) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) (h.norm_superpose_le fun K _ => ?_) 2
    rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  · have h1 := h.tendsto_superpose (c := c) (w := fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ)))
      (by fun_prop : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))).continuousOn hc
    have h2 := (h1.mono_left hT).norm.pow 2
    rw [norm_zero, zero_pow two_ne_zero] at h2
    exact h2

omit hR hD h in
lemma measurableSet_beyond (a : ℝ) : MeasurableSet {x : Space3 | a < ‖x‖} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

/-- The exact packet is square integrable at every time. -/
theorem memLp_wholePacket (t : ℝ) : MemLp (L.wholePacket φ c t) 2 := by
  have ho := measurableSet_beyond L.core
  have hs : {x : Space3 | L.core < ‖x‖} ⊆ {x | x ≠ 0} := fun x hx => norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx).ne'
  rw [wholePacket, memLp_indicator_iff_restrict ho.nullMeasurableSet]
  have m1 : AEStronglyMeasurable (L.packet φ c t) (volume.restrict {x : Space3 | L.core < ‖x‖}) :=
    (continuousOn_packet hR hD h t).aestronglyMeasurable ho
  have m2 : AEStronglyMeasurable (L.scatteredPacket φ c t) (volume.restrict {x : Space3 | L.core < ‖x‖}) :=
    ((continuousOn_scatteredPacket hR hD h t).mono hs).aestronglyMeasurable ho
  have p1 : MemLp (freePacket φ c t) 2 (volume.restrict {x : Space3 | L.core < ‖x‖}) := (memLp_freePacket h t).restrict _
  have p2 : MemLp (L.scatteredPacket φ c t) 2 (volume.restrict {x : Space3 | L.core < ‖x‖}) := by
    refine (memLp_two_iff_integrable_sq_norm m2).2 ?_
    have := (integral_scatteredPacket (c := c) (t := t) hR hD h isCone_univ).1
    rwa [univ_inter] at this
  have p3 : MemLp (fun x => L.packet φ c t x - (freePacket φ c t x + L.scatteredPacket φ c t x)) 2
      (volume.restrict {x : Space3 | L.core < ‖x‖}) :=
    (memLp_two_iff_integrable_sq_norm (m1.sub (p1.aestronglyMeasurable.add m2))).2 (integrableOn_rest hR hD h t)
  exact (p3.add (p1.add p2)).ae_eq (ae_of_all _ fun x => by simp only [Pi.add_apply, sub_add_cancel])

/-- **After the collision the exact packet is the free one with the momentum amplitudes `outMomenta`**, in
the mean square over all space. -/
theorem packet_out (hc : 0 < c) :
    Tendsto (fun t => ∫ x, ‖L.wholePacket φ c t x - freePacket (L.outMomenta φ) c t x‖ ^ 2) atTop (𝓝 0) := by
  have ho := measurableSet_beyond L.core
  have hχ := isPacket_scatteredMomenta hR hD h
  have hθ := isPacket_outMomenta hR hD h
  have hS : ∀ {f : Space3 → ℂ} {S : Set Space3}, MeasurableSet S →
      ∫ x, ‖S.indicator f x‖ ^ 2 = ∫ x in S, ‖f x‖ ^ 2 := fun {f S} hS => by
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have ef : ∀ t x, freePacket (L.outMomenta φ) c t x =
      freePacket φ c t x + freePacket (L.scatteredMomenta φ) c t x := fun t x => freePacket_outMomenta h hχ t x
  -- beyond the core: the rest, and the outgoing waves against the free packet
  have a1 : Tendsto (fun t => ∫ x, ‖{x : Space3 | L.core < ‖x‖}.indicator (fun x => L.scatteredPacket φ c t x -
      freePacket (L.scatteredMomenta φ) c t x) x‖ ^ 2) atTop (𝓝 0) := by
    simp only [hS ho]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_scattered_free hR hD h hc)
      (Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm
      ((memLp_scatteredPacket hR hD h hc ht).sub (memLp_freePacket hχ t)).aestronglyMeasurable).1
      ((memLp_scatteredPacket hR hD h hc ht).sub (memLp_freePacket hχ t))) (ae_of_all _ fun x => sq_nonneg _)
  -- and in the core
  have a2 : Tendsto (fun t => ∫ x, ‖{x : Space3 | L.core < ‖x‖}ᶜ.indicator (fun x => -freePacket (L.outMomenta φ) c t x) x‖ ^ 2)
      atTop (𝓝 0) := by
    simp only [hS ho.compl, norm_neg]
    exact tendsto_freePacket_core hθ atTop_le_cocompact hc.ne' L.core
  have a3 : Tendsto (fun t => ∫ x, ‖{x : Space3 | L.core < ‖x‖}.indicator (fun x => L.packet φ c t x -
      (freePacket φ c t x + L.scatteredPacket φ c t x)) x‖ ^ 2) atTop (𝓝 0) := by
    simp only [hS ho]
    exact packet_after hR hD h hc
  have m1 : ∀ᶠ t in atTop, MemLp ({x : Space3 | L.core < ‖x‖}.indicator (fun x => L.scatteredPacket φ c t x -
      freePacket (L.scatteredMomenta φ) c t x)) 2 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact ((memLp_scatteredPacket hR hD h hc ht).sub (memLp_freePacket hχ t)).indicator ho.nullMeasurableSet
  have m2 : ∀ t, MemLp ({x : Space3 | L.core < ‖x‖}ᶜ.indicator (fun x => -freePacket (L.outMomenta φ) c t x)) 2 :=
    fun t => (memLp_freePacket hθ t).neg.indicator ho.compl.nullMeasurableSet
  have m3 : ∀ᶠ t in atTop, MemLp ({x : Space3 | L.core < ‖x‖}.indicator (fun x => L.packet φ c t x -
      (freePacket φ c t x + L.scatteredPacket φ c t x))) 2 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine (((memLp_wholePacket (c := c) hR hD h t).sub ((memLp_freePacket (c := c) h t).add
      (memLp_scatteredPacket hR hD h hc ht))).indicator ho.nullMeasurableSet).ae_eq (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
    · simp only [indicator_of_mem hx, Pi.sub_apply, Pi.add_apply, wholePacket]
    · simp only [indicator_of_notMem hx]
  have b1 := tendsto_sq_add m1 (Eventually.of_forall m2) a1 a2
  have b2 := tendsto_sq_add m3 (m1.and (Eventually.of_forall m2) |>.mono fun t ht => ht.1.add ht.2) a3 b1
  refine b2.congr fun t => integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  congr 2
  rw [wholePacket, ef]
  by_cases hx : x ∈ {x : Space3 | L.core < ‖x‖}
  · have hx' : x ∉ {x : Space3 | L.core < ‖x‖}ᶜ := fun h => h hx
    simp only [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem hx', ef]
    ring
  · have hx' : x ∈ {x : Space3 | L.core < ‖x‖}ᶜ := hx
    simp only [Pi.add_apply, indicator_of_notMem hx, indicator_of_mem hx', ef]
    ring

/-- **Where the atoms are found, in any direction**: the probability in a cone tends to that of the momenta
`outMomenta` in it. In the directions of the beam this includes the interference of the beam with the
scattered atoms. -/
theorem packet_in_every_cone (hc : 0 < c) {C : Set Space3} (hC : IsCone C) :
    Tendsto (fun t => ∫ x in C, ‖L.wholePacket φ c t x‖ ^ 2) atTop
      (𝓝 ((2 * Real.pi) ^ 3 * ∫ K in C, ‖L.outMomenta φ K‖ ^ 2)) := by
  have hπ := Real.pi_pos
  have hθ := isPacket_outMomenta hR hD h
  have sq : ∀ {f : Space3 → ℂ}, MemLp f 2 → Integrable fun x => ‖f x‖ ^ 2 := fun {f} hf =>
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  -- the free packet far away
  have e1 : ∀ t : ℝ, 0 < t → ∫ x in C, ‖farPacket c (L.outMomenta φ) t x‖ ^ 2 =
      (2 * Real.pi) ^ 3 * ∫ K in C, ‖L.outMomenta φ K‖ ^ 2 := fun t ht => by
    have e2 : ∀ x, ‖farPacket c (L.outMomenta φ) t x‖ ^ 2 = ((2 * Real.pi) ^ 3) ^ 2 *
        ‖farWave (2 * c) 1 (fun w => L.outMomenta φ ((2 * Real.pi) • w)) x t‖ ^ 2 := fun x => by
      rw [farPacket, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [e2]
    rw [integral_const_mul, setIntegral_norm_sq_farWave (by positivity) one_pos ht _ hC.measurable hC.smul_mem_iff,
      ← integral_indicator hC.measurable, ← integral_indicator hC.measurable]
    have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
      (fun K : Space3 => C.indicator (fun K => ‖L.outMomenta φ K‖ ^ 2) K) (2 * Real.pi) (hR := by positivity)
    rw [finrank_euclideanSpace_fin] at h1
    have e3 : ∀ w : Space3, C.indicator (fun w => ‖L.outMomenta φ ((2 * Real.pi) • w)‖ ^ 2) w =
        C.indicator (fun K => ‖L.outMomenta φ K‖ ^ 2) ((2 * Real.pi) • w) := fun w => by
      have h2 := hC.smul_mem_iff w (2 * Real.pi) (by positivity)
      by_cases hw : w ∈ C
      · rw [indicator_of_mem hw, indicator_of_mem (h2.2 hw)]
      · rw [indicator_of_notMem hw, indicator_of_notMem fun h3 => hw (h2.1 h3)]
    simp only [e3]
    rw [h1, smul_eq_mul]
    field_simp
  -- times from one on
  have hm : ∀ t : ℝ, 0 < max t 1 := fun t => lt_max_of_lt_right one_pos
  have hmt : Tendsto (fun t : ℝ => max t 1) atTop atTop := tendsto_atTop_mono (fun t => le_max_left t 1) tendsto_id
  have m1 := fun t => memLp_wholePacket (c := c) hR hD h (max t 1)
  have m2 := fun t => memLp_freePacket (c := c) hθ (max t 1)
  have m3 := fun t => memLp_farPacket (c := c) hθ hc (hm t)
  have small : ∀ {f g : ℝ → Space3 → ℂ}, (∀ t, MemLp (f t) 2) → (∀ t, MemLp (g t) 2) →
      Tendsto (fun t => ∫ x, ‖f t x - g t x‖ ^ 2) atTop (𝓝 0) →
      Tendsto (fun t => ∫ x in C, ‖f t x - g t x‖ ^ 2) atTop (𝓝 0) := fun {f g} mf mg hfg =>
    squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _)
      (fun t => setIntegral_le_integral (sq ((mf t).sub (mg t))) (ae_of_all _ fun x => sq_nonneg _)) hfg
  obtain ⟨i1, t1⟩ := tendsto_sq_of_sub (μ := volume.restrict C) (T := atTop)
    (f := fun t => freePacket (L.outMomenta φ) c (max t 1)) (g := fun t => farPacket c (L.outMomenta φ) (max t 1))
    (fun t => (m2 t).aestronglyMeasurable.restrict) (fun t => (sq ((m2 t).sub (m3 t))).integrableOn)
    (fun t => (sq (m3 t)).integrableOn) (small m2 m3 ((tendsto_farPacket hθ hc).comp hmt))
    (tendsto_const_nhds.congr fun t => (e1 _ (hm t)).symm)
  obtain ⟨-, t2⟩ := tendsto_sq_of_sub (μ := volume.restrict C) (T := atTop)
    (f := fun t => L.wholePacket φ c (max t 1)) (g := fun t => freePacket (L.outMomenta φ) c (max t 1))
    (fun t => (m1 t).aestronglyMeasurable.restrict) (fun t => (sq ((m1 t).sub (m2 t))).integrableOn)
    i1 (small m1 m2 ((packet_out hR hD h hc).comp hmt)) t1
  refine t2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [max_eq_left ht]

end LongTail

end PhyslibColdAtoms.Scattering
