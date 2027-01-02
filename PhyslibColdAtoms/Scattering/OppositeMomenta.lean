/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketTrialStability
import PhyslibColdAtoms.Scattering.MomentaSlopes

/-!
# A pair measurement on opposite momentum half-spaces

## Overview

Take the two alternatives `K` and `-K` for each relative momentum with positive first
component. They belong to disjoint half-spaces. The separating plane has zero volume,
so each pair is counted once. The magnitudes of the momenta can range over an interval.

## Key results

* `integral_opposite` combines an integral over the two branches into one over all momenta.
* `opposite_weight` shows that the preparation weight is the full squared norm.
* `opposite_distance` relates the errors of both branches to the distance from an even packet.

## Hypotheses

One pair of distinguishable atoms, fixed total momentum and square-integrable relative
amplitudes. The ideal analysers mix each momentum with its opposite. They leave the
absolute value of every momentum component unresolved.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter

/-- Relative momenta on the positive side of the first coordinate plane. -/
def positiveHalf : Set Space3 := {x | 0 < x 0}

/-- The two alternatives are labelled by volume on a single half-space. -/
noncomputable def halfVolume : Measure Space3 := volume.restrict positiveHalf

/-- A fixed choice of four phases, with 85% detection efficiency and a missing atom
assigned `+1`. The alternatives at each unresolved label are `K` and `-K`. -/
noncomputable def oppositeTrialS (x : SquareIntegrable) : ℝ :=
  packetTrialS halfVolume x (fun k => x (-k)) (17 / 20) 0

private lemma measurable_positiveHalf : MeasurableSet positiveHalf :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma plane_null : (volume : Measure Space3) {x | x 0 = 0} = 0 := by
  let A := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).toLinearMap
  change volume (LinearMap.ker A : Set Space3) = 0
  apply Measure.addHaar_submodule
  intro he
  have h : (EuclideanSpace.single 0 1 : Space3) ∈ LinearMap.ker A := by rw [he]; trivial
  change (EuclideanSpace.single 0 1 : Space3) 0 = 0 at h
  simp at h

/-- The two opposite branches account for the full integral, including all radii. -/
theorem integral_opposite {g : Space3 → ℝ} (hg : Integrable g) :
    (∫ k, g k + g (-k) ∂halfVolume) = ∫ k, g k := by
  have hp := Measure.measurePreserving_neg (volume : Measure Space3)
  have hset : positiveHalf =ᵐ[volume] (Neg.neg ⁻¹' positiveHalfᶜ : Set Space3) := by
    have hn : ∀ᵐ x : Space3, x 0 ≠ 0 := by
      rw [ae_iff]
      simpa using plane_null
    filter_upwards [hn] with x hx
    change (0 < x 0) ↔ (¬0 < (-x) 0)
    simp only [PiLp.neg_apply, not_lt, neg_nonpos]
    exact (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hx))).symm
  have hneg : Integrable (fun x => g (-x)) :=
    (hp.integrable_comp_emb (MeasurableEquiv.neg Space3).measurableEmbedding).2 hg
  unfold halfVolume
  rw [integral_add hg.integrableOn hneg.integrableOn,
    setIntegral_congr_set hset (f := fun x => g (-x)),
    hp.setIntegral_preimage_emb (MeasurableEquiv.neg Space3).measurableEmbedding g positiveHalfᶜ,
    integral_add_compl measurable_positiveHalf hg]

/-- The two opposite amplitudes are square integrable on the labels used in the measurement. -/
theorem memLp_opposite (x : SquareIntegrable) :
    MemLp (fun k => x k) 2 halfVolume ∧ MemLp (fun k => x (-k)) 2 halfVolume := by
  have hp := Measure.measurePreserving_neg (volume : Measure Space3)
  exact ⟨(Lp.memLp x).restrict _, ((Lp.memLp x).comp_measurePreserving hp).restrict _⟩

/-- No part of the pair weight is discarded at the boundary or outside the two branches. -/
theorem opposite_weight (x : SquareIntegrable) :
    branchWeight halfVolume x (fun k => x (-k)) = ‖x‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  exact integral_opposite ((Lp.memLp x).integrable_norm_pow two_ne_zero)

/-- For an even target, combining the two branch errors gives exactly the
squared norm of the error of the full relative momentum packet. -/
theorem opposite_distance (x : SquareIntegrable) {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    (he : ∀ k, f (-k) = f k) :
    (∫ k, (‖x k - f k‖ ^ 2 + ‖x (-k) - f k‖ ^ 2) ∂halfVolume) = ‖x - hf.toLp f‖ ^ 2 := by
  have hi : Integrable (fun k => ‖x k - f k‖ ^ 2) :=
    ((Lp.memLp x).sub hf).integrable_norm_pow two_ne_zero
  have hg := integral_opposite hi
  simp only [he] at hg
  rw [hg, norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub x (hf.toLp f), hf.coeFn_toLp] with k hx hk
  rw [hx, Pi.sub_apply, hk]

/-- Each half of an even packet carries exactly half of the squared norm. -/
theorem half_weight_even {f : Space3 → ℂ} (hf : MemLp f 2 volume) (he : ∀ k, f (-k) = f k) :
    (∫ k, ‖f k‖ ^ 2 ∂halfVolume) = ‖hf.toLp f‖ ^ 2 / 2 := by
  have hi := hf.integrable_norm_pow two_ne_zero
  have hg := integral_opposite hi
  have hw : ‖hf.toLp f‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun k hk => by simpa only using congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)
  have h : Integrable (fun k => ‖f k‖ ^ 2) halfVolume := hi.integrableOn
  simp only [he, integral_add h h] at hg
  rw [hw, ← hg]
  ring

/-- A relative error of at most `1/7` from an even target leaves a violation at
85% efficiency. The estimate includes all pairs with a missing detection. -/
theorem oppositeTrialS_gt_two (x : SquareIntegrable) {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    (he : ∀ k, f (-k) = f k) (hp : 0 < ‖hf.toLp f‖)
    (hx : ‖x - hf.toLp f‖ ≤ ‖hf.toLp f‖ / 7) :
    0 < branchWeight halfVolume x (fun k => x (-k)) ∧ 2 < oppositeTrialS x := by
  obtain ⟨hu, hw⟩ := memLp_opposite x
  apply packetTrialS_close_joint_of_integral hu hw (hf.restrict positiveHalf)
  · rw [half_weight_even hf he]
    positivity
  · rw [opposite_distance x hf he, half_weight_even hf he]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith [sq_nonneg ‖hf.toLp f‖]

end PhyslibColdAtoms.Scattering
