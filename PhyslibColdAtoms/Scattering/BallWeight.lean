/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BallSymmetry
import PhyslibColdAtoms.Scattering.ShellMass

/-!
# The fraction of a packet in two transverse balls

## Overview

For the radial shell beam the two reflected balls have equal weight. A
perturbation of the incoming packet can reduce the weight in either ball.
As they are disjoint, the sum of their squared errors is bounded by the
squared error of the whole state. This gives a lower bound on the fraction
of the perturbed packet that lies in their union.

## Key results

* `branchWeight_union` identifies the weight with the integral on the union
  of two disjoint selections related by an orthogonal map.
* `transverse_weight` gives an absolute lower bound before normalisation.
* `transverse_fraction` gives a selected fraction of at least `1/2300`.

## Hypotheses

A unit hard sphere, a nominal incoming packet `shellInput` and an absolute
input error of at most `1/2000` in its normalisation. At the time considered
the first ball must hold weight at least `1/56000` for the nominal packet.
The fraction concerns the momentum distribution before detection. A physical
preparation rate requires a source and a selection model.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set LongTail

/-- For disjoint selections, the branch weight equals the weight of their union. -/
theorem branchWeight_union {A : Set Space3} (T : Space3 ≃ₗᵢ[ℝ] Space3)
    (hA : MeasurableSet A) (hd : Disjoint A (T '' A)) (x : SquareIntegrable) :
    branchWeight (volume.restrict A) x (fun k => x (T k)) =
      ∫ k in A ∪ T '' A, ‖x k‖ ^ 2 := by
  have hT : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  let f := fun k : Space3 => ‖x k‖ ^ 2
  have hi : Integrable f := (Lp.memLp x).integrable_norm_pow two_ne_zero
  have hj : Integrable (f ∘ T) := T.measurePreserving.integrable_comp_of_integrable hi
  change (∫ k in A, f k + (f ∘ T) k) = ∫ k in A ∪ T '' A, f k
  rw [integral_add hi.integrableOn hj.integrableOn,
    setIntegral_union hd (hT.measurableSet_image' hA) hi.integrableOn hi.integrableOn]
  exact congrArg ((∫ k in A, f k) + ·) (T.measurePreserving.setIntegral_image_emb hT f A).symm

private lemma weight_perturbation (A : Set Space3) (x y : SquareIntegrable) :
    11 * (∫ k in A, ‖y k‖ ^ 2) ≤ 12 * (∫ k in A, ‖x k‖ ^ 2) + 132 * ‖x - y‖ ^ 2 := by
  have hx : IntegrableOn (fun k => ‖x k‖ ^ 2) A :=
    ((Lp.memLp x).integrable_norm_pow two_ne_zero).integrableOn
  have hy : IntegrableOn (fun k => ‖y k‖ ^ 2) A :=
    ((Lp.memLp y).integrable_norm_pow two_ne_zero).integrableOn
  have hi : Integrable (fun k => ‖x k - y k‖ ^ 2) :=
    ((Lp.memLp x).sub (Lp.memLp y)).integrable_norm_pow two_ne_zero
  have hd : (∫ k in A, ‖x k - y k‖ ^ 2) ≤ ‖x - y‖ ^ 2 := by
    refine (setIntegral_le_integral hi (ae_of_all _ fun k => sq_nonneg _)).trans_eq ?_
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x y] with k hk
    rw [hk, Pi.sub_apply]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 132)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hx.const_mul _) (hi.integrableOn.const_mul _)]
  refine integral_mono (hy.const_mul _) ((hx.const_mul _).add (hi.integrableOn.const_mul _)) ?_
  intro k
  have hb := norm_le_norm_add_norm_sub' (y k) (x k)
  rw [norm_sub_rev] at hb
  dsimp only
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2, sq_nonneg (‖x k‖ - 11 * ‖x k - y k‖)]

/-- The selected weight stays above a positive threshold under a small perturbation, even if the two
balls no longer have equal weight. -/
theorem transverse_weight (t : ℝ)
    (hn : (1 / 56000 : ℝ) ≤ ∫ k in transverseRegion, ‖sphereMeasurement t shellInput k‖ ^ 2)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 2000) :
    let x := sphereMeasurement t g
    1 / 33400 ≤ branchWeight (volume.restrict transverseRegion) x
      (fun k => x (swapTransverse k)) := by
  let x := sphereMeasurement t g
  let y := sphereMeasurement t shellInput
  let A := transverseRegion ∪ swapTransverse '' transverseRegion
  let S := hardSphere 1 (by norm_num)
  have hd : ‖x - y‖ = ‖g - shellInput‖ :=
    norm_measuredFlight_sub S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t g shellInput
  have hA : 2 * (1 / 56000 : ℝ) ≤ ∫ k in A, ‖y k‖ ^ 2 := by
    rw [← branchWeight_union swapTransverse measurableSet_transverseRegion transverseRegion_disjoint,
      branchWeight]
    refine (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (sphereMeasurement_invariant t swapTransverse)] with k h
    simp only [y, h, two_mul]
  dsimp only
  rw [branchWeight_union swapTransverse measurableSet_transverseRegion transverseRegion_disjoint]
  change 1 / 33400 ≤ ∫ k in A, ‖x k‖ ^ 2
  linarith only [weight_perturbation A x y, hA, pow_le_pow_left₀ (norm_nonneg _) (hd.le.trans hg) 2]

/-- The selected fraction survives a small perturbation, even if the two
balls no longer have equal weight. -/
theorem transverse_fraction (t : ℝ)
    (hn : (1 / 56000 : ℝ) ≤ ∫ k in transverseRegion, ‖sphereMeasurement t shellInput k‖ ^ 2)
    {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 2000) :
    let x := sphereMeasurement t g
    ‖x‖ ^ 2 / 2300 ≤ branchWeight (volume.restrict transverseRegion) x
      (fun k => x (swapTransverse k)) := by
  let x := sphereMeasurement t g
  let S := hardSphere 1 (by norm_num)
  have hx : ‖x‖ = ‖g‖ :=
    norm_measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t g
  have hz : ‖shellInput‖ ≤ 0.2615 := by
    nlinarith only [shellInput_sq, Real.pi_lt_d2, norm_nonneg shellInput]
  have hx' : ‖x‖ ≤ 0.2620 := by linarith only [hx, norm_sub_norm_le g shellInput, hg, hz]
  refine le_trans ?_ (transverse_weight t hn hg)
  change ‖x‖ ^ 2 / 2300 ≤ (1 / 33400 : ℝ)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx' 2]

end PhyslibColdAtoms.Scattering
