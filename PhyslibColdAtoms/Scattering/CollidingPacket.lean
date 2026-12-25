/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketHalo
import PhyslibColdAtoms.TimeOfFlight.Cones

/-!
# The collision of a wave packet

## Overview

Two atoms come in as a packet of relative motion with the momentum amplitudes `φ(K)`. Long before the
collision the exact packet is the free one. Long after it, it is the free one plus an outgoing wave
with the amplitude `f` of the stationary scattering wave. In directions into which no atom flew before,
the atoms found afterwards are counted by `|f|²`.

## Key results

* `LongTail.packet_before` : before the collision, `∫ |Ψ - Ψ_free|² → 0`.
* `LongTail.packet_after` : after it, `∫ |Ψ - Ψ_free - Ψ_scattered|² → 0`.
* `LongTail.packet_in_cone` : **where the atoms are found**, `2π ∫ |k² ∫ φ(ke) f(k, e → n) dΩ(e)|² dk`
  per solid angle.
* `IsPacket.freePacket_cone` : a free packet leaves every direction that none of its momenta has.

## Hypotheses

Those of `PacketParts`. The integrals go over all space beyond the core. The exact packet solves the
equation of motion by `PacketEquation`. Not proved: that it is the only solution with this start. The
directions of the beam, where the beam interferes with the scattered atoms, are in `OutMomenta`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-! ## A. Two families of waves that come close have the same probability -/

private lemma sq_add_le {a b : ℂ} {η : ℝ} (hη : 0 < η) :
    |‖a + b‖ ^ 2 - ‖b‖ ^ 2| ≤ (1 + 1 / η) * ‖a‖ ^ 2 + η * ‖b‖ ^ 2 := by
  have h1 := norm_add_le a b
  have h2 := norm_sub_norm_le b (-a)
  rw [sub_neg_eq_add, norm_neg, add_comm b a] at h2
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hs := norm_nonneg (a + b)
  have h3 : 2 * ‖a‖ * ‖b‖ ≤ 1 / η * ‖a‖ ^ 2 + η * ‖b‖ ^ 2 := by
    have h4 := sq_nonneg (‖a‖ - η * ‖b‖)
    rw [← sub_nonneg]
    have e : 1 / η * ‖a‖ ^ 2 + η * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ = (‖a‖ - η * ‖b‖) ^ 2 / η := by
      field_simp; ring
    rw [e]; positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg ha hs, mul_nonneg ha hb]
  · nlinarith [mul_nonneg ha hs, mul_nonneg ha hb]

/-- If the difference of two families of waves disappears, their probabilities have the same limit. -/
lemma tendsto_sq_of_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : Filter ℝ} {f g : ℝ → α → ℂ}
    {ℓ : ℝ} (hm : ∀ t, AEStronglyMeasurable (f t) μ) (hi : ∀ t, Integrable (fun x => ‖f t x - g t x‖ ^ 2) μ)
    (hg : ∀ t, Integrable (fun x => ‖g t x‖ ^ 2) μ)
    (h1 : Tendsto (fun t => ∫ x, ‖f t x - g t x‖ ^ 2 ∂μ) T (𝓝 0))
    (h2 : Tendsto (fun t => ∫ x, ‖g t x‖ ^ 2 ∂μ) T (𝓝 ℓ)) :
    (∀ t, Integrable (fun x => ‖f t x‖ ^ 2) μ) ∧ Tendsto (fun t => ∫ x, ‖f t x‖ ^ 2 ∂μ) T (𝓝 ℓ) := by
  have key : ∀ {η : ℝ}, 0 < η → ∀ t x, |‖f t x‖ ^ 2 - ‖g t x‖ ^ 2| ≤
      (1 + 1 / η) * ‖f t x - g t x‖ ^ 2 + η * ‖g t x‖ ^ 2 := fun {η} hη t x => by
    have := sq_add_le (a := f t x - g t x) (b := g t x) hη
    rwa [sub_add_cancel] at this
  have hf : ∀ t, Integrable (fun x => ‖f t x‖ ^ 2) μ := fun t => by
    refine Integrable.mono' (((hi t).const_mul (1 + 1 / 1)).add ((hg t).const_mul (1 + 1))) ((hm t).norm.pow 2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := (abs_le.1 (key one_pos t x)).2
    simp only [Pi.add_apply]
    linarith
  refine ⟨hf, ?_⟩
  have h3 : Tendsto (fun t => ∫ x, ‖f t x‖ ^ 2 ∂μ - ∫ x, ‖g t x‖ ^ 2 ∂μ) T (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (|ℓ| + 1)) := ⟨_, rfl⟩
    have hℓ : 0 < |ℓ| + 1 := by positivity
    have hη0 : 0 < η := by rw [hη]; positivity
    have h4 : Tendsto (fun t => (1 + 1 / η) * ∫ x, ‖f t x - g t x‖ ^ 2 ∂μ) T (𝓝 0) := by
      simpa using h1.const_mul (1 + 1 / η)
    filter_upwards [h4.eventually_lt_const (half_pos hε),
      h2.eventually_lt_const (lt_of_le_of_lt (le_abs_self ℓ) (lt_add_one _))] with t h5 h6
    rw [dist_zero_right, ← integral_sub (hf t) (hg t)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (((hi t).const_mul (1 + 1 / η)).add ((hg t).const_mul η))
      (ae_of_all _ fun x => key hη0 t x)) ?_
    simp only [Pi.add_apply]
    rw [integral_add ((hi t).const_mul _) ((hg t).const_mul _), integral_const_mul, integral_const_mul]
    have h7 : η * ∫ x, ‖g t x‖ ^ 2 ∂μ ≤ η * (|ℓ| + 1) := by gcongr
    have h8 : η * (|ℓ| + 1) = ε / 2 := by rw [hη]; field_simp
    linarith
  simpa using h3.add h2

/-! ## B. The free packet -/

namespace IsPacket

variable {k₁ k₂ c : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ)
include h

omit h in
/-- The free packet as a free wave with the spectrum `φ(2πw)`. -/
lemma freePacket_eq (t : ℝ) (x : Space3) : freePacket φ c t x =
    ((2 * Real.pi) ^ 3 : ℝ) • TimeOfFlight.wave (2 * c) 1 (0 : Space3) (fun w => φ ((2 * Real.pi) • w)) x t := by
  have hπ := Real.pi_pos
  have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
    (fun K : Space3 => energyPhase c t ‖K‖ * (φ K * Complex.exp (Complex.I * (inner ℝ K x : ℝ)))) (2 * Real.pi)
    (hR := by positivity)
  rw [finrank_euclideanSpace_fin] at h1
  rw [freePacket, superpose, TimeOfFlight.wave]
  have e : ∀ w : Space3, Complex.exp (Complex.I * TimeOfFlight.phase (2 * c) 1 0 x t w) *
      φ ((2 * Real.pi) • w) = energyPhase c t ‖(2 * Real.pi) • w‖ *
        (φ ((2 * Real.pi) • w) * Complex.exp (Complex.I * (inner ℝ ((2 * Real.pi) • w) x : ℝ))) := fun w => by
    rw [mul_left_comm, mul_comm _ (φ _)]
    congr 1
    rw [energyPhase, ← Complex.exp_add]
    congr 1
    simp only [TimeOfFlight.phase, inner_zero_left, inner_zero_right, norm_zero, inner_smul_left, conj_trivial,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ e), h1, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- **An empty direction stays empty** for the free packet. -/
theorem freePacket_cone (hc : 0 < c) {C : Set Space3} (hC : IsCone C) (h0 : ∀ K ∈ C, φ K = 0) :
    (∀ t, Integrable fun x => ‖freePacket φ c t x‖ ^ 2) ∧
      Tendsto (fun t => ∫ x in C, ‖freePacket φ c t x‖ ^ 2) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨F, hF⟩ := (isCompact_shell k₁ k₂).exists_bound_of_continuousOn h.continuous.continuousOn
  have h2 : MemLp φ 2 := h.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_shell k₁ k₂) h.range)
  have g1 : Integrable fun w : Space3 => φ ((2 * Real.pi) • w) :=
    (integrable_comp_smul_iff volume φ hne).2 h.integrable
  have g2 : MemLp (fun w : Space3 => φ ((2 * Real.pi) • w)) 2 := by
    refine Continuous.memLp_of_hasCompactSupport (h.continuous.comp (continuous_const_smul _)) ?_
    exact (HasCompactSupport.intro (isCompact_shell k₁ k₂) h.range).comp_smul hne
  have e : ∀ t x, ‖freePacket φ c t x‖ ^ 2 = ((2 * Real.pi) ^ 3) ^ 2 *
      ‖TimeOfFlight.wave (2 * c) 1 (0 : Space3) (fun w => φ ((2 * Real.pi) • w)) x t‖ ^ 2 := fun t x => by
    rw [freePacket_eq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  simp only [e]
  refine ⟨fun t => (TimeOfFlight.integral_norm_sq_wave_spectrum g1 g2 t).1.const_mul _, ?_⟩
  simp only [integral_const_mul]
  have h3 := TimeOfFlight.tendsto_wave_cone (ħ := 2 * c) (m := 1) (by positivity) one_pos g1 g2 hC.measurable
    hC.smul_mem_iff fun w hw => h0 _ ((hC.smul_mem_iff w _ (by positivity)).2 hw)
  simpa using h3.const_mul (((2 * Real.pi) ^ 3) ^ 2)

end IsPacket

/-! ## C. Before and after the collision -/

namespace LongTail

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ) (hc : 0 < c)
include hR hD h hc

/-- **Before the collision the packet is the free one**: the exact waves with the amplitudes `φ(K)`
describe two atoms that come in with the momentum distribution `|φ|²`. -/
theorem packet_before : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖},
    ‖L.packet φ c t x - freePacket φ c t x‖ ^ 2) atBot (𝓝 0) := by
  have ho : MeasurableSet {x : Space3 | L.core < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  refine (tendsto_sq_of_sub (g := fun t x => L.scatteredPacket φ c t x) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    ?_ (tendsto_scattered_early hR hD h hc)).2
  · exact ((continuousOn_packet hR hD h t).sub (h.continuous_freePacket t).continuousOn).aestronglyMeasurable ho
  · exact (integrableOn_rest (c := c) hR hD h t).congr (ae_of_all _ fun x => by dsimp only; rw [sub_sub])
  · have := (integral_scatteredPacket (c := c) (t := t) hR hD h isCone_univ).1
    rwa [univ_inter] at this
  · simp only [sub_sub]
    exact tendsto_rest hR hD h hc.ne' atBot_le_cocompact

/-- **After the collision it is the free packet plus the outgoing wave with the amplitude `f`.** -/
theorem packet_after : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖},
    ‖L.packet φ c t x - (freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^ 2) atTop (𝓝 0) :=
  tendsto_rest hR hD h hc.ne' atTop_le_cocompact

/-- **Where the atoms are found**: in any cone of directions into which no atom flew before the
collision, the probability after it is `2π ∫ |k² ∫ φ(ke) f(k, e → n) dΩ(e)|² dk` per solid angle, with
the amplitude `f` of the partial-wave series. -/
theorem packet_in_cone {C : Set Space3} (hC : IsCone C) (h0 : ∀ K ∈ C, φ K = 0) :
    Tendsto (fun t => ∫ x in C ∩ {x | L.core < ‖x‖}, ‖L.packet φ c t x‖ ^ 2) atTop
      (𝓝 (∫ n in {n : Direction | (n : Space3) ∈ C},
        (2 * Real.pi * ∫ k in k₁..k₂, ‖L.haloAmplitude φ n k‖ ^ 2) ∂solidAngle)) := by
  have ho : MeasurableSet {x : Space3 | L.core < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hCo := hC.measurable.inter ho
  have hs : C ∩ {x | L.core < ‖x‖} ⊆ {x : Space3 | L.core < ‖x‖} := inter_subset_right
  obtain ⟨iF, tF⟩ := h.freePacket_cone hc hC h0
  have cS : ∀ t, ContinuousOn (L.scatteredPacket φ c t) (C ∩ {x | L.core < ‖x‖}) := fun t =>
    (continuousOn_scatteredPacket hR hD h t).mono fun x hx =>
      norm_ne_zero_iff.1 (L.core_nonneg.trans_lt hx.2).ne'
  -- the free packet is gone
  obtain ⟨i1, t1⟩ := tendsto_sq_of_sub (μ := volume.restrict (C ∩ {x | L.core < ‖x‖})) (T := atTop)
    (f := fun t x => freePacket φ c t x + L.scatteredPacket φ c t x) (g := fun t x => L.scatteredPacket φ c t x)
    (fun t => (((h.continuous_freePacket t).continuousOn).add (cS t)).aestronglyMeasurable hCo)
    (fun t => by simp only [add_sub_cancel_right]; exact (iF t).integrableOn)
    (fun t => (integral_scatteredPacket hR hD h hC).1)
    (by
      simp only [add_sub_cancel_right]
      refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) tF
      exact setIntegral_mono_set (iF t).integrableOn (ae_of_all _ fun x => sq_nonneg _)
        (ae_of_all _ fun x hx => hx.1))
    (tendsto_scattered_late hR hD h hc hC)
  -- and so is the rest
  refine (tendsto_sq_of_sub (μ := volume.restrict (C ∩ {x | L.core < ‖x‖})) (T := atTop)
    (f := fun t x => L.packet φ c t x) (g := fun t x => freePacket φ c t x + L.scatteredPacket φ c t x)
    (fun t => ((continuousOn_packet hR hD h t).mono hs).aestronglyMeasurable hCo)
    (fun t => (integrableOn_rest hR hD h t).mono_set hs) i1 ?_ t1).2
  refine squeeze_zero (fun t => integral_nonneg fun x => sq_nonneg _) (fun t => ?_) (packet_after hR hD h hc)
  exact setIntegral_mono_set (integrableOn_rest hR hD h t) (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ fun x hx => hx.2)

end LongTail

end PhyslibColdAtoms.Scattering
