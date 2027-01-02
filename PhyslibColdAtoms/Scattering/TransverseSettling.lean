/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RadialSettling
import PhyslibColdAtoms.Scattering.BallPacking
import PhyslibColdAtoms.Scattering.BallWeight

/-!
# A finite-time Bell margin for a pair of transverse balls

## Overview

In the radial reference state the probability of a ball depends only on its
size and its distance from the origin. The same symmetry holds for its
squared settling error. Forty-eight copies of the selected ball fit at the
same radius without overlap. Thus the full squared error divided by 48
bounds the error in one ball. This lets us retain a positive local weight
when allowing for the finite time of the measurement.

## Key results

* `transverse_nominal_weight` supplies the lower bound on the first ball
  from time 88 onwards.
* `selected_mismatch_le` bounds the difference of amplitudes at paired momenta
  by the distance to a symmetric packet.
* `transverse_by_88` gives a fraction of at least `1/2300` in the two balls
  and `S > 2.054` for every allowed perturbation.

## Hypotheses

The relative wave scatters from a unit hard sphere with unit kinetic
coefficient. The incoming amplitude differs from `shellBeam` by at most
`1/2000` in absolute L² norm. We select one distinguishable pair at fixed
total momentum in the balls of radius `1/32` at `(1/4, 0, 0)` and `(0, 1/4, 0)`
before choosing the settings. Ideal local splitters mix modes related by
reflection. Detection efficiency is 85% on both sides, independent of the
setting and outcome. Missed atoms score `+1`. The selected fraction describes
the momentum distribution before detection. The incident state already has
correlations. No production rate or laser implementation is assumed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set LongTail

/-- The first ball contains enough of the scattered packet to tolerate a
small preparation error. The weight uses the unnormalised incident state. -/
theorem transverse_nominal_weight {t : ℝ} (ht : 88 ≤ t) :
    1 / 56000 ≤ ∫ K in transverseRegion, ‖sphereMeasurement t shellInput K‖ ^ 2 := by
  let S := hardSphere 1 (by norm_num)
  let L := LongTail.ofShortRange S
  let x := sphereMeasurement t shellInput
  let y := fun K : Space3 => energyPhase 1 t ‖K‖ * L.outMomenta shellBeam K
  have norm_y (K : Space3) : ‖y K‖ = ‖shellBeam K‖ := by
    simp [y, L, S, shellBeam_out_phase, norm_energyPhase, Complex.norm_exp]
  have hy : MemLp y 2 := by
    have h := isPacket_outMomenta S.core_lt_ofShortRange S.tail_ofShortRange shellBeam_isPacket
    exact shellBeam_isPacket.memLp.congr_norm
      (((continuous_energyPhase 1 t).comp continuous_norm).aestronglyMeasurable.mul
        h.memLp.aestronglyMeasurable) (ae_of_all _ fun K => (norm_y K).symm)
  have hi := (Lp.memLp x).integrable_norm_pow two_ne_zero
  have hj : Integrable fun K => ‖x K - y K‖ ^ 2 :=
    ((Lp.memLp x).sub hy).integrable_norm_pow two_ne_zero
  have he : (∫ K in transverseRegion, ‖shellBeam K‖ ^ 2) ≤
      ∫ K in transverseRegion, 2 * (‖x K‖ ^ 2 + ‖x K - y K‖ ^ 2) := by
    refine setIntegral_mono_on shellBeam_isPacket.integrable_norm_sq.integrableOn
      ((hi.add hj).const_mul 2).integrableOn measurableSet_transverseRegion ?_
    intro K _
    have h := norm_le_norm_add_norm_sub' (y K) (x K)
    rw [norm_sub_rev] at h
    rw [← norm_y]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖x K‖ - ‖x K - y K‖)]
  rw [integral_const_mul, integral_add hi.integrableOn hj.integrableOn] at he
  obtain ⟨T, hT⟩ := exists_transverse_packing
  have hb : (∫ K in transverseRegion, ‖x K - y K‖ ^ 2) ≤ shellDistance t ^ 2 / 48 :=
    radial_restriction_bound t T hT
  change 1 / 56000 ≤ ∫ K in transverseRegion, ‖x K‖ ^ 2
  linarith only [he, hb, shellBeam_transverse_weight_strong, shellDistance_sq_at_88 ht]

/-- Two disjoint regions count each error once. The reference packet `y`
needs to be symmetric only on the paired modes. -/
theorem selected_mismatch_le {A : Set Space3} (T : Space3 ≃ₗᵢ[ℝ] Space3)
    (hA : MeasurableSet A) (hd : Disjoint A (T '' A)) (x y : SquareIntegrable)
    (he : ∀ᵐ k ∂(volume.restrict A), y (T k) = y k) :
    (∫ k in A, ‖x k - x (T k)‖ ^ 2) ≤ 2 * ‖x - y‖ ^ 2 := by
  let z := x - y
  have hm (p : SquareIntegrable) : MemLp (fun k => p (T k)) 2 :=
    (Lp.memLp p).comp_measurePreserving T.measurePreserving
  have hi : Integrable (fun k => ‖x k - x (T k)‖ ^ 2) :=
    ((Lp.memLp x).sub (hm x)).integrable_norm_pow two_ne_zero
  have hj := (Lp.memLp z).integrable_norm_pow two_ne_zero
  have hk := (hm z).integrable_norm_pow two_ne_zero
  have hw : branchWeight (volume.restrict A) z (fun k => z (T k)) ≤ ‖z‖ ^ 2 := by
    rw [branchWeight_union T hA hd, norm_sq_eq_integral]
    exact setIntegral_le_integral hj (ae_of_all _ fun _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2))
  rw [branchWeight, ← integral_const_mul]
  refine integral_mono_ae hi.integrableOn ((hj.add hk).const_mul 2).integrableOn ?_
  have hsub := Lp.coeFn_sub x y
  filter_upwards [he, ae_restrict_of_ae hsub,
    ae_restrict_of_ae (T.measurePreserving.quasiMeasurePreserving.ae hsub)] with k h h₁ h₂
  have he' : x k - x (T k) = z k - z (T k) := by
    simp only [z, h₁, h₂, Pi.sub_apply, h, sub_sub_sub_cancel_right]
  rw [he']
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (z k) (z (T k))) 2,
    sq_nonneg (‖z k‖ - ‖z (T k)‖)]

/-- By time 88 the selected fraction and the CHSH margin both have positive
lower bounds, even for asymmetric errors in the input. The test retains
every trial of the selected pair, including missed detections. -/
theorem transverse_by_88 {t : ℝ} (ht : 88 ≤ t) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 2000) :
    let x := sphereMeasurement t g
    let p := branchWeight (volume.restrict transverseRegion) x (fun k => x (swapTransverse k))
    0 < p ∧ ‖x‖ ^ 2 / 2300 ≤ p ∧ 2.054 < selectedTrialS transverseRegion swapTransverse x := by
  let x := sphereMeasurement t g
  let y := sphereMeasurement t shellInput
  let p := branchWeight (volume.restrict transverseRegion) x (fun k => x (swapTransverse k))
  have hn := transverse_nominal_weight ht
  have hp : 1 / 33400 ≤ p := transverse_weight t hn hg
  have hp' : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨hp', transverse_fraction t hn hg, ?_⟩
  let S := hardSphere 1 (by norm_num)
  have he : ‖x - y‖ = ‖g - shellInput‖ :=
    norm_measuredFlight_sub S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t g shellInput
  have hm := selected_mismatch_le swapTransverse measurableSet_transverseRegion
    transverseRegion_disjoint x y (ae_restrict_of_ae (sphereMeasurement_invariant t swapTransverse))
  have hq : (∫ k in transverseRegion, ‖x k - x (swapTransverse k)‖ ^ 2) / p ≤ 167 / 10000 := by
    rw [div_le_iff₀ hp']
    linarith only [hp, hm, pow_le_pow_left₀ (norm_nonneg _) (he.le.trans hg) 2]
  have htwo : (707 : ℝ) / 500 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hw : MemLp (fun k => x (swapTransverse k)) 2 (volume.restrict transverseRegion) :=
    ((Lp.memLp x).comp_measurePreserving swapTransverse.measurePreserving).restrict _
  change 2.054 < selectedTrialS transverseRegion swapTransverse x
  rw [selectedTrialS, packetTrialS_defect ((Lp.memLp x).restrict _) hw hp']
  linarith only [htwo, mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg 2)]

end PhyslibColdAtoms.Scattering
