/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OnlyFlight
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# A Gaussian packet in a collision

## Overview

A Gaussian packet `φ(K) = e^{-s²|K - K₀|²} e^{-iK·x₀}` has wave numbers down to zero and up to any size, so it
is not one of the packets on a range of energies. It is square integrable, and the results for all
square-integrable amplitudes hold for it, with the same formulas.

## Key results

* `freeFlight_ae_eq` : the free packet of a continuous, integrable and square-integrable amplitude is the
  integral `∫ φ(K) e^{iK·x} e^{-ic|K|²t} dK`.
* `gaussianPacket`, `gaussianPacket_facts` : the Gaussian amplitude is continuous, integrable and square integrable.
* `LongTail.gaussian_after` : **a Gaussian packet after a collision**: the free packet with the amplitudes
  `φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.
* `LongTail.IsFlight.eq_of_gaussian_start` : **no other solution starts as this Gaussian packet**.

## Hypotheses

Those of `AllPackets` for the potential: a core with the wave zero on it, a bounded potential, and
`|U| ≤ D/r⁶` from some distance on. The width `s` is positive.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- **The free packet is given by its integral** for a continuous amplitude that is integrable and square
integrable. -/
theorem freeFlight_ae_eq {φ : Space3 → ℂ} (hφ : Continuous φ) (h1 : Integrable φ) (h2 : MemLp φ 2) (c t : ℝ) :
    freeFlight c t (h2.toLp φ) =ᵐ[volume] freePacket φ c t := by
  have a1 := ((freeFlight c t).continuous.tendsto _).comp (tendsto_cutPacket hφ h2)
  obtain ⟨ns, hns, a2⟩ := (tendstoInMeasure_of_tendsto_Lp a1).exists_seq_tendsto_ae
  have a3 : ∀ᵐ x : Space3, ∀ n, freeFlight c t ((isPacket_cutPacket n hφ).memLp.toLp _) x = freePacket (cutPacket n φ) c t x := by
    refine ae_all_iff.2 fun n => ?_
    have h := isPacket_cutPacket n hφ
    rw [freeFlight, (isPacketMap_freePacket c t).extend_toLp h]
    exact (LongTail.memLp_freePacket (c := c) h t).coeFn_toLp
  have a4 : ∀ x, Tendsto (fun n => freePacket (cutPacket n φ) c t x) atTop (𝓝 (freePacket φ c t x)) := fun x => by
    have cE : Continuous fun K : Space3 => energyPhase c t ‖K‖ := (continuous_energyPhase c t).comp continuous_norm
    have cW : Continuous fun K : Space3 => Complex.exp (Complex.I * (inner ℝ K x : ℝ)) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun K => ‖φ K‖) (fun n => ?_) h1.norm (fun n => ae_of_all _ fun K => ?_) ?_
    · exact (cE.mul ((isPacket_cutPacket n hφ).continuous.mul cW)).aestronglyMeasurable
    · have b1 : ‖Complex.exp (Complex.I * (inner ℝ K x : ℝ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_energyPhase, one_mul, norm_mul, b1, mul_one, cutPacket, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (cutRange_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutRange_le_one _ _)
    · have hne : ∀ᵐ K : Space3, K ≠ 0 := by simp [ae_iff]
      filter_upwards [hne] with K hK
      have b1 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_cutRange (norm_pos_iff.2 hK))).mul_const (φ K)
      rw [Complex.ofReal_one, one_mul] at b1
      exact (b1.mul_const _).const_mul _
  filter_upwards [a2, a3] with x b1 b2
  refine tendsto_nhds_unique (b1.congr fun i => ?_) ((a4 x).comp hns.tendsto_atTop)
  exact b2 (ns i)

/-- **A Gaussian packet** about the wave vector `K₀` and the place `x₀`, with the width `s` in space. -/
noncomputable def gaussianPacket (s : ℝ) (K₀ x₀ K : Space3) : ℂ :=
  Real.exp (-(s ^ 2 * ‖K - K₀‖ ^ 2)) * Complex.exp (-(Complex.I * (inner ℝ K x₀ : ℝ)))

/-- It is continuous, integrable and square integrable. -/
theorem gaussianPacket_facts {s : ℝ} (hs : 0 < s) (K₀ x₀ : Space3) :
    Continuous (gaussianPacket s K₀ x₀) ∧ Integrable (gaussianPacket s K₀ x₀) ∧ MemLp (gaussianPacket s K₀ x₀) 2 := by
  have hc : Continuous (gaussianPacket s K₀ x₀) := by unfold gaussianPacket; fun_prop
  have hn : ∀ K, ‖gaussianPacket s K₀ x₀ K‖ = Real.exp (-(s ^ 2 * ‖K - K₀‖ ^ 2)) := fun K => by
    have h1 : ‖Complex.exp (-(Complex.I * (inner ℝ K x₀ : ℝ)))‖ = 1 := by
      rw [show -(Complex.I * (inner ℝ K x₀ : ℝ)) = ((-inner ℝ K x₀ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [gaussianPacket, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hg : ∀ b : ℝ, 0 < b → Integrable fun K : Space3 => Real.exp (-(b * ‖K - K₀‖ ^ 2)) := fun b hb => by
    have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space3) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
    have h2 := h1.comp_sub_right K₀
    refine h2.congr (ae_of_all _ fun K => ?_)
    dsimp only
    rw [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  refine ⟨hc, (integrable_norm_iff hc.aestronglyMeasurable).1 ((hg _ (by positivity)).congr (ae_of_all _ fun K => (hn K).symm)),
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ((hg (2 * s ^ 2) (by positivity)).congr (ae_of_all _ fun K => ?_))⟩
  dsimp only
  rw [hn, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- The Gaussian packet among the square-integrable amplitudes. -/
noncomputable def gaussian {s : ℝ} (hs : 0 < s) (K₀ x₀ : Space3) : SquareIntegrable :=
  (gaussianPacket_facts hs K₀ x₀).2.2.toLp _

namespace LongTail

variable {L : LongTail} {c D R s : ℝ} (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
include hR hD

/-- **A Gaussian packet after a collision** has the amplitudes `φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`:
the colliding packet approaches the free packet with these amplitudes. -/
theorem gaussian_after (hc : 0 < c) (hs : 0 < s) (K₀ x₀ : Space3) :
    ∃ θ : SquareIntegrable, θ =ᵐ[volume] L.outMomenta (gaussianPacket s K₀ x₀) ∧
      Tendsto (fun t => ‖flight hR hD hc t (gaussian hs K₀ x₀) - freeFlight c t θ‖) atTop (𝓝 0) :=
  ⟨scatteringOperator hR hD (gaussian hs K₀ x₀),
    scatteringOperator_continuous hR hD (gaussianPacket_facts hs K₀ x₀).1 (gaussianPacket_facts hs K₀ x₀).2.2,
    tendsto_flight_after hR hD hc _⟩

/-- **No other solution starts as this Gaussian packet**: a solution that approaches the free Gaussian packet
long before the collision is the colliding packet with these amplitudes at every time. -/
theorem IsFlight.eq_of_gaussian_start {Ψ : ℝ → Space3 → ℂ} (hΨ : L.IsFlight c Ψ) (hc : 0 < c) (hs : 0 < s)
    (K₀ x₀ : Space3) (h0 : Tendsto (fun t => ∫ x in {x : Space3 | L.core < ‖x‖},
      ‖Ψ t x - freePacket (gaussianPacket s K₀ x₀) c t x‖ ^ 2) atBot (𝓝 0)) (t : ℝ) :
    ∀ᵐ x : Space3, L.core < ‖x‖ → Ψ t x = flight hR hD hc t (gaussian hs K₀ x₀) x := by
  obtain ⟨h1, h2, h3⟩ := gaussianPacket_facts hs K₀ x₀
  refine hΨ.ae_eq_flight_of_start hR hD hc _ (h0.congr fun t => ?_) t
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (freeFlight_ae_eq h1 h2 h3 c t)] with x hx
  rw [gaussian, hx]

end LongTail

end PhyslibColdAtoms.Scattering
