/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TransverseClock

/-!
# The share of the settling error in a transverse ball

## Overview

The shell beam, its measured momenta and its freely propagated outgoing state
are invariant under every orthogonal change of frame. Each rotated copy of the
selected ball therefore carries the same integral of the squared error. If
48 such balls are disjoint, at most one forty-eighth of the full squared
error lies in the selected ball.

## Key results

* `sphereMeasurement_invariant` gives invariance at every time, including
  during the collision.
* `radial_restriction_bound` bounds the error in the first transverse region
  using a packing of congruent balls.

## Hypotheses

The incident packet is `shellBeam` and the scatterer is a unit hard sphere.
The estimate assumes a family of 48 orthogonal maps whose images of
`transverseRegion` are pairwise disjoint.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set LongTail

/-- All orthogonal changes of frame preserve the measured momentum amplitudes
of the radial input, up to a null set for each map and time. -/
theorem sphereMeasurement_invariant (t : ℝ) (T : Space3 ≃ₗᵢ[ℝ] Space3) :
    ∀ᵐ K : Space3, sphereMeasurement t shellInput (T K) = sphereMeasurement t shellInput K := by
  let S := hardSphere 1 (by norm_num)
  have hin : turnedOp T shellInput = shellInput := by
    refine Lp.ext ?_
    have hi := shellBeam_isPacket.memLp.coeFn_toLp
    filter_upwards [coeFn_turnedOp T shellInput, T.measurePreserving.quasiMeasurePreserving.ae hi,
      hi] with K h a b
    exact h.trans (a.trans ((show shellBeam (T K) = shellBeam K by
      rw [shellBeam, shellBeam, T.norm_map]).trans b.symm))
  have hout : sphereMeasurement t shellInput = turnedOp T (sphereMeasurement t shellInput) := by
    have h := measuredFlight_turn S.core_lt_ofShortRange S.tail_ofShortRange
      (by norm_num : (0 : ℝ) < 1) t T shellInput
    rw [hin] at h
    exact h
  have he := coeFn_turnedOp T (sphereMeasurement t shellInput)
  rw [← hout] at he
  exact he.symm

/-- A nonnegative integrable density invariant under orthogonal maps
has the same integral over each image. Summing over finitely many
disjoint copies bounds their total contribution by the full integral. -/
lemma integral_disjoint_copies {ι : Type*} [Fintype ι]
    {g : Space3 → ℝ} (hi : Integrable g) (hp : ∀ K, 0 ≤ g K)
    (he : ∀ T : Space3 ≃ₗᵢ[ℝ] Space3, ∀ᵐ K : Space3, g (T K) = g K)
    {A : Set Space3} (ha : MeasurableSet A) (T : ι → (Space3 ≃ₗᵢ[ℝ] Space3))
    (h : Set.PairwiseDisjoint Set.univ (fun i => T i '' A)) :
    Fintype.card ι * (∫ K in A, g K) ≤ ∫ K, g K := by
  let B (i : ι) := T i '' A
  have hB (i : ι) : MeasurableSet (B i) :=
    (T i).toHomeomorph.measurableEmbedding.measurableSet_image' ha
  have heq (i : ι) : (∫ K in B i, g K) = ∫ K in A, g K := by
    rw [show B i = T i '' A from rfl,
      (T i).measurePreserving.setIntegral_image_emb (T i).toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (ae_restrict_of_ae (he (T i)))
  have hu := setIntegral_le_integral (s := ⋃ i, B i) hi (ae_of_all _ hp)
  rw [integral_iUnion_fintype hB (fun i j hij => h (mem_univ i) (mem_univ j) hij)
    (fun _ => hi.integrableOn)] at hu
  simpa only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hu

/-- If 48 orthogonal images of the transverse ball are disjoint, its squared
error is at most the full squared error divided by 48. -/
theorem radial_restriction_bound (t : ℝ) (T : Fin 48 → (Space3 ≃ₗᵢ[ℝ] Space3))
    (h : Set.PairwiseDisjoint Set.univ (fun i => T i '' transverseRegion)) :
    let S := hardSphere 1 (by norm_num)
    let L := LongTail.ofShortRange S
    (∫ K in transverseRegion, ‖sphereMeasurement t shellInput K -
      energyPhase 1 t ‖K‖ * L.outMomenta shellBeam K‖ ^ 2) ≤ shellDistance t ^ 2 / 48 := by
  let S := hardSphere 1 (by norm_num)
  let L := LongTail.ofShortRange S
  let x := sphereMeasurement t shellInput
  let y := fun K : Space3 => energyPhase 1 t ‖K‖ * L.outMomenta shellBeam K
  let g := fun K : Space3 => ‖x K - y K‖ ^ 2
  have hr := S.core_lt_ofShortRange
  have hd := S.tail_ofShortRange
  have hθ := isPacket_outMomenta hr hd shellBeam_isPacket
  obtain ⟨hy, _, he⟩ := measuredFlight_comparison hr hd (by norm_num : (0 : ℝ) < 1)
    shellInput hθ.memLp t
  have hi : Integrable g := ((Lp.memLp x).sub hy).integrable_norm_pow two_ne_zero
  have hdist : (∫ K, g K) = shellDistance t ^ 2 := by
    rw [← scatteringOperator_toLp hr hd shellBeam_isPacket] at he
    have he' : ‖x - hy.toLp y‖ = shellDistance t := he
    rw [← he', norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x (hy.toLp y), hy.coeFn_toLp] with K a b
    change hy.toLp y K = y K at b
    simp only [g, a, Pi.sub_apply, b]
  have hinv (U : Space3 ≃ₗᵢ[ℝ] Space3) : ∀ᵐ K : Space3, g (U K) = g K := by
    filter_upwards [sphereMeasurement_invariant t U] with K hK
    have hy' : y (U K) = y K := by
      simp only [y, L, S, shellBeam_out_phase, shellBeam, U.norm_map]
    simp only [g, x, hK, hy']
  have hb := integral_disjoint_copies hi (fun _ => sq_nonneg _) hinv
    measurableSet_transverseRegion T h
  rw [hdist, Fintype.card_fin, Nat.cast_ofNat] at hb
  change (∫ K in transverseRegion, g K) ≤ shellDistance t ^ 2 / 48
  linarith

end PhyslibColdAtoms.Scattering
