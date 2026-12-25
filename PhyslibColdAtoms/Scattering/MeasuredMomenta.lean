/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OutMomenta

/-!
# The momentum amplitudes of the colliding packet

## Overview

The momentum amplitudes of a wave are its Fourier transform. For the exact packet of two atoms they are
`momenta`. Without the phases `e^{-ic|K|²t}` of the free flight they settle long after the
collision, in the mean square, to `outMomenta`: the beam plus the scattered atoms with the amplitude `f`.

## Key results

* `momenta` : the momentum amplitudes of a square integrable wave; `momenta_freePacket` : those of a
  free packet are `φ(K) e^{-ic|K|²t}`; `integral_norm_sq_momenta` : Plancherel's theorem.
* `LongTail.tendsto_momenta` : **the momenta of the atoms after the collision**.

## Hypotheses

Those of `PacketParts`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter TimeOfFlight FourierTransform
open scoped Topology ContDiff

/-! ## A. The Fourier transform that goes back -/

/-- For a function that is integrable and square integrable, the inverse Fourier transform on `L²` is the
Fourier integral at the opposite point. -/
theorem fourierInv_toLp_ae {f : Space3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) =ᵐ[volume] fun x => 𝓕 f (-x) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    ((continuous_fourier h1).comp continuous_neg).locallyIntegrable fun g hg hs => ?_
  have hs' : HasCompactSupport fun x => (g x : ℂ) := hs.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hg' : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  let G : SchwartzMap Space3 ℂ := hs'.toSchwartzMap hg'
  have hG : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, g x • (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) x =
      Lp.toTemperedDistribution (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) G := by
    rw [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hG, Complex.real_smul, smul_eq_mul])
  have e2 : Lp.toTemperedDistribution (𝓕⁻ (h2.toLp f) : Lp ℂ 2 (volume : Measure Space3)) G =
      ∫ x, (𝓕⁻ G) x • f x := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have hflip : (innerₗ Space3).flip = innerₗ Space3 := by
    ext a b; exact real_inner_comm a b
  have h1' : Integrable (fun x => f (-x)) := h1.comp_neg
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure Space3))
    (ν := (volume : Measure Space3)) (L := innerₗ Space3) Real.continuous_fourierChar
    (by exact continuous_inner) (G.integrable (μ := volume)) h1'
  rw [hflip] at key
  have e3 : ∀ x, (𝓕⁻ G) x = 𝓕 (G : Space3 → ℂ) (-x) := fun x => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have e4 : ∀ x, 𝓕 (fun y => f (-y)) x = 𝓕 f (-x) := fun x => by
    rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  rw [e1, e2]
  simp only [e3]
  rw [← integral_neg_eq_self]
  simp only [neg_neg]
  refine Eq.trans key (integral_congr_ae (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [← e4]
  simp only [hG, Complex.real_smul, smul_eq_mul]
  rfl

/-! ## B. The momentum amplitudes of a wave -/

/-- **The momentum amplitudes** `(2π)⁻³ ∫ Ψ(x) e^{-i⟨K, x⟩} dx` of a wave, with the Fourier transform on `L²`.
Zero for a wave that is not square integrable. -/
noncomputable def momenta (Ψ : Space3 → ℂ) (K : Space3) : ℂ := by
  classical
  exact if h : MemLp Ψ 2 then
    (((2 * Real.pi) ^ 3)⁻¹ : ℝ) * (𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3)) ((2 * Real.pi)⁻¹ • K) else 0

lemma momenta_eq {Ψ : Space3 → ℂ} (h : MemLp Ψ 2) (K : Space3) : momenta Ψ K =
    (((2 * Real.pi) ^ 3)⁻¹ : ℝ) * (𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3)) ((2 * Real.pi)⁻¹ • K) := by
  rw [momenta, dite_eq_left h]

private lemma ae_scaled {p : Space3 → Prop} (h : ∀ᵐ w, p w) : ∀ᵐ K : Space3, p ((2 * Real.pi)⁻¹ • K) := by
  have hne : (2 * Real.pi)⁻¹ ≠ 0 := by have := Real.pi_pos; positivity
  have h1 : ∀ᵐ w ∂(Measure.map (fun K : Space3 => (2 * Real.pi)⁻¹ • K) volume), p w := by
    rw [Measure.map_addHaar_smul _ hne]
    exact Measure.ae_smul_measure h _
  exact ae_of_ae_map (measurable_const_smul _).aemeasurable h1

lemma memLp_momenta {Ψ : Space3 → ℂ} (h : MemLp Ψ 2) : MemLp (momenta Ψ) 2 := by
  have hne : (2 * Real.pi)⁻¹ ≠ 0 := by have := Real.pi_pos; positivity
  have h2 := memLp_comp_smul (Lp.memLp (𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3))) hne
  exact (h2.const_mul _).ae_eq (ae_of_all _ fun K => (momenta_eq h K).symm)

/-- **Plancherel's theorem**: `(2π)³ ∫ |momenta|² = ∫ |Ψ|²`. -/
theorem integral_norm_sq_momenta {Ψ : Space3 → ℂ} (h : MemLp Ψ 2) :
    (2 * Real.pi) ^ 3 * ∫ K, ‖momenta Ψ K‖ ^ 2 = ∫ x, ‖Ψ x‖ ^ 2 := by
  have hπ := Real.pi_pos
  have h1 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3)
    (fun w => ‖(𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3)) w‖ ^ 2) (R := 2 * Real.pi) (by positivity)
  rw [finrank_euclideanSpace_fin, integral_norm_sq_Lp, Lp.norm_fourier_eq, ← integral_norm_sq_Lp] at h1
  have h2 : ∫ x, ‖(h.toLp Ψ) x‖ ^ 2 = ∫ x, ‖Ψ x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [h.coeFn_toLp] with x hx; rw [hx])
  have e : ∀ K, ‖momenta Ψ K‖ ^ 2 = (((2 * Real.pi) ^ 3)⁻¹) ^ 2 *
      ‖(𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3)) ((2 * Real.pi)⁻¹ • K)‖ ^ 2 := fun K => by
    rw [momenta_eq h, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [e]
  rw [integral_const_mul, h1, h2, smul_eq_mul]
  field_simp

lemma momenta_sub {Ψ Φ : Space3 → ℂ} (h : MemLp Ψ 2) (g : MemLp Φ 2) :
    ∀ᵐ K, momenta (fun x => Ψ x - Φ x) K = momenta Ψ K - momenta Φ K := by
  have hs : MemLp (fun x => Ψ x - Φ x) 2 := h.sub g
  have e1 : hs.toLp (fun x => Ψ x - Φ x) = h.toLp Ψ - g.toLp Φ := MemLp.toLp_sub h g
  have e2 : (𝓕 (hs.toLp fun x => Ψ x - Φ x) : Lp ℂ 2 (volume : Measure Space3)) =
      𝓕 (h.toLp Ψ) - 𝓕 (g.toLp Φ) := by
    rw [e1]; exact map_sub (Lp.fourierTransformₗᵢ Space3 ℂ) _ _
  have e3 := ae_scaled (Lp.coeFn_sub (𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3)) (𝓕 (g.toLp Φ)))
  filter_upwards [e3] with K hK
  rw [momenta_eq hs, momenta_eq h, momenta_eq g, e2, hK, Pi.sub_apply, mul_sub]

/-- **The momentum amplitudes of a free packet** are the ones it is made of, with the phases of the flight. -/
theorem momenta_freePacket {k₁ k₂ c : ℝ} {φ : Space3 → ℂ} (h : IsPacket k₁ k₂ φ) (t : ℝ) :
    ∀ᵐ K, momenta (freePacket φ c t) K = energyPhase c t ‖K‖ * φ K := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := LongTail.spectrum_facts h
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℂ, g = fun w => (((2 * Real.pi) ^ 3 : ℝ) : ℂ) *
      (energyPhase c t ‖(2 * Real.pi) • w‖ * φ ((2 * Real.pi) • w)) := ⟨_, rfl⟩
  have cE : Continuous fun w : Space3 => energyPhase c t ‖(2 * Real.pi) • w‖ :=
    (continuous_energyPhase c t).comp (by fun_prop)
  have g1 : Integrable g := by
    rw [hg]
    exact (h1.bdd_mul cE.aestronglyMeasurable (ae_of_all _ fun w => (norm_energyPhase c t _).le)).const_mul _
  have g2 : MemLp g 2 := by
    rw [hg]
    have g3 : MemLp (fun w : Space3 => energyPhase c t ‖(2 * Real.pi) • w‖ * φ ((2 * Real.pi) • w)) 2 :=
      h2.of_le (cE.aestronglyMeasurable.mul h2.aestronglyMeasurable)
        (ae_of_all _ fun w => (by rw [norm_mul, norm_energyPhase, one_mul] :
          ‖energyPhase c t ‖(2 * Real.pi) • w‖ * φ ((2 * Real.pi) • w)‖ ≤ ‖φ ((2 * Real.pi) • w)‖))
    exact g3.const_mul _
  have hf := LongTail.memLp_freePacket (c := c) h t
  -- the packet is the transform of these
  have e : ∀ x, 𝓕 g (-x) = freePacket φ c t x := fun x => by
    rw [IsPacket.freePacket_eq, Complex.real_smul, TimeOfFlight.wave, Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [TimeOfFlight.phase, inner_zero_left, inner_zero_right, norm_zero, inner_neg_right, smul_eq_mul, hg,
      energyPhase, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [mul_left_comm, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
    congr 3
    push_cast
    ring
  have e1 : hf.toLp (freePacket φ c t) = 𝓕⁻ (g2.toLp g) := by
    refine Lp.ext ?_
    filter_upwards [hf.coeFn_toLp, fourierInv_toLp_ae g1 g2] with x a b
    rw [a, b, e]
  have e2 : (𝓕 (hf.toLp (freePacket φ c t)) : Lp ℂ 2 (volume : Measure Space3)) = g2.toLp g := by
    rw [e1]; exact FourierTransform.fourier_fourierInv_eq _
  filter_upwards [ae_scaled g2.coeFn_toLp] with K hK
  rw [momenta_eq hf, e2, hK, hg]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-! ## C. The momenta after the collision -/

namespace LongTail

variable {L : LongTail} {φ : Space3 → ℂ} {c : ℝ} {D R k₁ k₂ : ℝ}
  (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (h : IsPacket k₁ k₂ φ)
include hR hD h

/-- **The momenta of the atoms after the collision**: without the phase of the flight the momentum
amplitudes of the exact packet settle to `outMomenta`, the beam and the scattered atoms with the
amplitude `f`. -/
theorem tendsto_momenta (hc : 0 < c) :
    Tendsto (fun t => ∫ K, ‖momenta (L.wholePacket φ c t) K - energyPhase c t ‖K‖ * L.outMomenta φ K‖ ^ 2) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have hθ := isPacket_outMomenta hR hD h
  have h1 := (packet_out hR hD h hc).const_mul (((2 * Real.pi) ^ 3)⁻¹)
  rw [mul_zero] at h1
  refine h1.congr fun t => ?_
  have m1 := memLp_wholePacket (c := c) hR hD h t
  have m2 := memLp_freePacket (c := c) hθ t
  have m3 : MemLp (fun x => L.wholePacket φ c t x - freePacket (L.outMomenta φ) c t x) 2 := m1.sub m2
  rw [← integral_norm_sq_momenta m3, inv_mul_cancel_left₀ (by positivity)]
  refine integral_congr_ae ?_
  filter_upwards [momenta_sub m1 m2, momenta_freePacket (c := c) hθ t] with K a b
  rw [a, b]

end LongTail

end PhyslibColdAtoms.Scattering
