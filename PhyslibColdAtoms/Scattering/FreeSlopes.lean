/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.AllPackets
import PhyslibColdAtoms.Scattering.SpaceEnergy
import PhyslibColdAtoms.Scattering.UnitaryFlow

/-!
# The slopes of a free packet

## Overview

A free packet with the amplitude `θ` is smooth in space. Its slope along an axis is the free packet with the amplitude
`iK_j θ`, and `-ΔΨ` is the one with the amplitude `|K|²θ`. In time it changes at the rate `-ic` times the latter, in
the mean square.

## Key results

* `IsPacket.contDiff_freePacket` : a free packet is smooth.
* `IsPacket.fderiv_freePacket`, `IsPacket.laplacian_freePacket` : its slopes.
* `IsPacket.integral_sq_step_le` : **its change in time**, up to the square of the time step.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Laplacian FourierTransform
open scoped Topology ContDiff

/-- The amplitude of the slope along an axis. -/
noncomputable def slopeAmp (i : Fin 3) (θ : Space3 → ℂ) (K : Space3) : ℂ := Complex.I * (K i : ℝ) * θ K

/-- The amplitude times the energy `|K|²`. -/
noncomputable def energyAmp (θ : Space3 → ℂ) (K : Space3) : ℂ := (‖K‖ ^ 2 : ℝ) * θ K

namespace IsPacket

variable {k₁ k₂ c : ℝ} {θ : Space3 → ℂ} (h : IsPacket k₁ k₂ θ)
include h

/-- An amplitude times a continuous function. -/
lemma mul_left {a : Space3 → ℂ} (ha : Continuous a) : IsPacket k₁ k₂ fun K => a K * θ K :=
  ⟨h.pos, h.le, ha.mul h.continuous, fun K hK => by rw [h.range K hK, mul_zero]⟩

lemma slopeAmp (i : Fin 3) : IsPacket k₁ k₂ (slopeAmp i θ) := h.mul_left (by fun_prop)

lemma energyAmp : IsPacket k₁ k₂ (energyAmp θ) := h.mul_left (by fun_prop)

omit h in
/-- The free packet as a Fourier transform. -/
lemma freePacket_fourier (c t : ℝ) (x : Space3) : freePacket θ c t x = 𝓕 (fun K => energyPhase c t ‖K‖ * θ K) (-(2 * Real.pi)⁻¹ • x) := by
  rw [Real.fourier_eq', freePacket, superpose]
  refine integral_congr_ae (ae_of_all _ fun K => ?_)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : Complex.exp (((-2 * Real.pi * inner ℝ K (-(2 * Real.pi)⁻¹ • x) : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (inner ℝ K x : ℝ)) := by
    congr 1
    rw [inner_smul_right]
    push_cast
    field_simp
  beta_reduce
  rw [e1, smul_eq_mul]; ring

/-- **A free packet is smooth in space.** -/
theorem contDiff_freePacket (c t : ℝ) : ContDiff ℝ ∞ (freePacket θ c t) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕 fun K => energyPhase c t ‖K‖ * θ K) := by
    refine Real.contDiff_fourier fun n _ => ?_
    have h2 := h.mul_left (a := fun K : Space3 => ((‖K‖ ^ n : ℝ) : ℂ)) (by fun_prop)
    refine h2.integrable.norm.congr (ae_of_all _ fun K => ?_)
    beta_reduce
    rw [norm_mul, norm_mul, norm_energyPhase, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [show freePacket θ c t = fun x => 𝓕 (fun K => energyPhase c t ‖K‖ * θ K) (-(2 * Real.pi)⁻¹ • x) from funext (freePacket_fourier c t)]
  exact h1.comp (contDiff_const_smul _)

/-- The slope along an axis. -/
lemma fderiv_freePacket (c t : ℝ) (i : Fin 3) (x : Space3) :
    fderiv ℝ (freePacket θ c t) x (axis i) = freePacket (Scattering.slopeAmp i θ) c t x := by
  have h1 : HasDerivAt (fun s : ℝ => freePacket θ c t (x + s • axis i)) (fderiv ℝ (freePacket θ c t) x (axis i)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add x
    have h3 : HasFDerivAt (freePacket θ c t) (fderiv ℝ (freePacket θ c t) x) (x + (0 : ℝ) • axis i) := by
      rw [zero_smul, add_zero]
      exact ((h.contDiff_freePacket c t).differentiable (by simp) x).hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  refine h1.unique ?_
  have ei : ∀ K : Space3, inner ℝ K (axis i) = K i := fun K => by
    simp [axis, EuclideanSpace.inner_single_right]
  have cw : ∀ x, Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ)) := fun x => by fun_prop
  have h4 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Space3)) (𝕜 := ℝ) (x₀ := (0 : ℝ)) (s := univ)
    (F := fun s K => energyPhase c t ‖K‖ * (θ K * Complex.exp (Complex.I * (inner ℝ K (x + s • axis i) : ℝ))))
    (F' := fun s K => energyPhase c t ‖K‖ * (Scattering.slopeAmp i θ K * Complex.exp (Complex.I * (inner ℝ K (x + s • axis i) : ℝ))))
    (bound := fun K => ‖Scattering.slopeAmp i θ K‖) univ_mem (Eventually.of_forall fun s => (h.integrable_phase (cw _).continuousOn).aestronglyMeasurable)
    (h.integrable_phase (cw _).continuousOn) ((h.slopeAmp i).integrable_phase (cw _).continuousOn).aestronglyMeasurable
    (ae_of_all _ fun K s _ => ?_) (h.slopeAmp i).integrable.norm (ae_of_all _ fun K s _ => ?_)
  · simpa [freePacket, superpose] using h4.2
  · rw [norm_mul, norm_energyPhase, one_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have h5 : HasDerivAt (fun s : ℝ => ((inner ℝ K (x + s • axis i) : ℝ) : ℂ)) ((K i : ℝ) : ℂ) s := by
      have h6 : HasDerivAt (fun s : ℝ => (inner ℝ K (x + s • axis i) : ℝ)) (K i) s := by
        simp only [inner_add_right, inner_smul_right, ei]
        simpa using ((hasDerivAt_id s).mul_const (K i)).const_add (inner ℝ K x : ℝ)
      exact h6.ofReal_comp
    refine (((h5.const_mul Complex.I).cexp.const_mul (θ K)).const_mul (energyPhase c t ‖K‖)).congr_deriv ?_
    rw [Scattering.slopeAmp]; ring

/-- **The curvature of a free packet.** -/
lemma laplacian_freePacket (c t : ℝ) (x : Space3) : (Δ (freePacket θ c t)) x = -freePacket (Scattering.energyAmp θ) c t x := by
  rw [laplacian_axes' (h.contDiff_freePacket c t)]
  have cw : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))) (shell k₁ k₂) := Continuous.continuousOn (by fun_prop)
  have e : ∀ i, fderiv ℝ (fun y => fderiv ℝ (freePacket θ c t) y (axis i)) x (axis i) = freePacket (Scattering.slopeAmp i (Scattering.slopeAmp i θ)) c t x := fun i => by
    rw [show (fun y => fderiv ℝ (freePacket θ c t) y (axis i)) = freePacket (Scattering.slopeAmp i θ) c t from funext (h.fderiv_freePacket c t i),
      (h.slopeAmp i).fderiv_freePacket]
  simp only [e, freePacket, superpose]
  rw [← integral_finsetSum _ fun i _ => ((h.slopeAmp i).slopeAmp i).integrable_phase cw, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun K => ?_)
  have h1 : ((‖K‖ ^ 2 : ℝ) : ℂ) = ((K 0 : ℝ) : ℂ) ^ 2 + ((K 1 : ℝ) : ℂ) ^ 2 + ((K 2 : ℝ) : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; push_cast; ring
  simp only [Scattering.slopeAmp, Scattering.energyAmp, Fin.sum_univ_three, h1]
  linear_combination (energyPhase c t ‖K‖ * Complex.exp (Complex.I * (inner ℝ K x : ℝ)) * θ K * (((K 0 : ℝ) : ℂ) ^ 2 + ((K 1 : ℝ) : ℂ) ^ 2 + ((K 2 : ℝ) : ℂ) ^ 2)) * Complex.I_sq

/-- What a step in time adds beyond the slope. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.stepAmp (c τ : ℝ) (θ : Space3 → ℂ) (K : Space3) : ℂ :=
  (energyPhase c τ ‖K‖ - 1 + Complex.I * (c * ‖K‖ ^ 2 * τ : ℝ)) * θ K

lemma stepAmp (c τ : ℝ) : IsPacket k₁ k₂ (stepAmp c τ θ) := h.mul_left (by
  have := (continuous_energyPhase c τ).comp (continuous_norm (E := Space3))
  simp only [Function.comp_def] at this
  fun_prop)

/-- One step in time. -/
lemma freePacket_step (c s t : ℝ) (x : Space3) : freePacket θ c s x - freePacket θ c t x -
    ((s - t : ℝ) : ℂ) * (-(Complex.I * c) * freePacket (Scattering.energyAmp θ) c t x) = freePacket (Scattering.stepAmp c (s - t) θ) c t x := by
  have cw : ContinuousOn (fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ))) (shell k₁ k₂) := Continuous.continuousOn (by fun_prop)
  have i1 : Integrable fun K => energyPhase c s ‖K‖ * (θ K * Complex.exp (Complex.I * (inner ℝ K x : ℝ))) -
      energyPhase c t ‖K‖ * (θ K * Complex.exp (Complex.I * (inner ℝ K x : ℝ))) := (h.integrable_phase cw).sub (h.integrable_phase cw)
  simp only [freePacket, superpose]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h.integrable_phase cw) (h.integrable_phase cw), ← integral_sub
    i1 (((h.energyAmp.integrable_phase cw).const_mul _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun K => ?_)
  have e : energyPhase c s ‖K‖ = energyPhase c t ‖K‖ * energyPhase c (s - t) ‖K‖ := by
    rw [energyPhase, energyPhase, energyPhase, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [Scattering.stepAmp, Scattering.energyAmp, e]
  push_cast; ring

/-- **The change of a free packet in time**: what a step adds beyond the slope is of the second order. -/
lemma integral_sq_step_le (hc : 0 < c) (s t : ℝ) :
    ∫ x, ‖freePacket (Scattering.stepAmp c (s - t) θ) c t x‖ ^ 2 ≤ (waveNorm * (c * k₂ ^ 2) ^ 2 * √(∫ K, ‖θ K‖ ^ 2) * (s - t) ^ 2) ^ 2 := by
  have k0 := h.pos.le.trans h.le
  rw [LongTail.integral_norm_sq_freePacket (h.stepAmp c (s - t)) t,
    show (waveNorm * (c * k₂ ^ 2) ^ 2 * √(∫ K, ‖θ K‖ ^ 2) * (s - t) ^ 2) ^ 2 =
      waveNorm ^ 2 * (((c * k₂ ^ 2) ^ 2) ^ 2 * (√(∫ K, ‖θ K‖ ^ 2) ^ 2 * ((s - t) ^ 2) ^ 2)) by ring, waveNorm_sq,
    Real.sq_sqrt (integral_nonneg fun K => sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show ((c * k₂ ^ 2) ^ 2) ^ 2 * ((∫ K, ‖θ K‖ ^ 2) * ((s - t) ^ 2) ^ 2) = ((c * k₂ ^ 2) ^ 2 * (s - t) ^ 2) ^ 2 * ∫ K, ‖θ K‖ ^ 2 by ring,
    ← integral_const_mul]
  have i1 : ∀ {φ : Space3 → ℂ}, IsPacket k₁ k₂ φ → Integrable fun K => ‖φ K‖ ^ 2 := fun hφ =>
    (memLp_two_iff_integrable_sq_norm hφ.memLp.aestronglyMeasurable).1 hφ.memLp
  refine integral_mono (i1 (h.stepAmp c (s - t))) ((i1 h).const_mul _) fun K => ?_
  beta_reduce
  by_cases hK : K ∈ shell k₁ k₂
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Scattering.stepAmp, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := norm_exp_sub_one_sub_le (-(c * ‖K‖ ^ 2 * (s - t)))
    have e : energyPhase c (s - t) ‖K‖ - 1 + Complex.I * (c * ‖K‖ ^ 2 * (s - t) : ℝ) =
        Complex.exp ((-(c * ‖K‖ ^ 2 * (s - t)) : ℝ) * Complex.I) - 1 - (-(c * ‖K‖ ^ 2 * (s - t)) : ℝ) * Complex.I := by
      rw [energyPhase, show -(Complex.I * ((c * ‖K‖ ^ 2 * (s - t) : ℝ) : ℂ)) = ((-(c * ‖K‖ ^ 2 * (s - t)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      push_cast; ring
    rw [e]
    refine h1.trans ?_
    rw [neg_sq, mul_pow]
    have := hK.2
    gcongr
  · rw [(h.stepAmp c (s - t)).range K hK, h.range K hK]; simp

end IsPacket

end PhyslibColdAtoms.Scattering
