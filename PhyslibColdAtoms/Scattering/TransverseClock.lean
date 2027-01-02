/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SelectedTrial
import PhyslibColdAtoms.Scattering.TransverseRegion
import PhyslibColdAtoms.Scattering.HardSphereClock

/-!
# A sufficient time to measure two transverse regions

## Overview

Restrict the measurement to two disjoint regions of momentum space. Only the
asymptotic amplitudes in the two regions need to agree under their pairing.
If the settling error plus the input error is at most one eighth of the
asymptotic norm on the first region, the pair has positive weight at the
time of selection and the test gives `S > 2`. The bound uses the full
time-dependent scattering state, including the part outside these regions.

## Key results

* `LongTail.selected_collision_trial` gives the error budget for any two
  regions paired by an orthogonal map. No global symmetry is required.
* `shellBeam_out_phase` evaluates the outgoing packet at every momentum.
* `transverse_clock` gives a numerical sufficient time for two balls of
  radius `1/32` centred at momentum `1/4` along the first and second axes.

## Hypotheses

One distinguishable pair at fixed total momentum. Selection precedes the
choice of settings. The ideal splitters mix paired modes at the same energy.
Each detector has efficiency 85%, independently, and a missed atom scores
`+1`. The CHSH value is conditional on preparing the pair in the two regions.
The numerical example uses a radial beam and a unit hard sphere. The beam
already has correlations. The threshold is conservative and gives no rate
of preparation per incident pair.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set

/-- The selected pair has positive weight and violates the CHSH bound.
Use disjoint regions `A` and `T '' A` for a physical two-branch selection. -/
theorem LongTail.selected_collision_trial {L : LongTail} {D R c k₁ k₂ M t : ℝ}
    (hR : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
    {A : Set Space3} {T : Space3 ≃ₗᵢ[ℝ] Space3} {f g : SquareIntegrable}
    {θ : Space3 → ℂ} (hθ : IsPacket k₁ k₂ θ) (hm : RayBounds M θ)
    (hf : scatteringOperator hR hD f = hθ.memLp.toLp θ)
    (hs : ∀ᵐ k ∂(volume.restrict A), θ (T k) = θ k)
    (hp : 0 < ∫ k in A, ‖θ k‖ ^ 2) (ht : 0 < t)
    (herr : (‖g - f‖ + L.settlingRate R D c k₁ k₂ * M / t) ^ 2 ≤
      (∫ k in A, ‖θ k‖ ^ 2) / 64) :
    let x := measuredFlight hR hD hc t g
    0 < branchWeight (volume.restrict A) x (fun k => x (T k)) ∧ 2 < selectedTrialS A T x := by
  let F (k : Space3) := energyPhase c t ‖k‖ * θ k
  obtain ⟨hF, _, hd⟩ := measuredFlight_comparison hR hD hc g hθ.memLp t
  let y := hF.toLp F
  have ha : ∀ᵐ k ∂(volume.restrict A), y (T k) = y k := by
    have h := T.measurePreserving.quasiMeasurePreserving.ae hF.coeFn_toLp
    filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae hF.coeFn_toLp, hs] with k a b d
    exact a.trans (by rw [b, T.norm_map, d])
  have hw : (∫ k in A, ‖y k‖ ^ 2) = ∫ k in A, ‖θ k‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hF.coeFn_toLp] with k hk
    rw [show y k = F k from hk]
    simp only [F, norm_mul, norm_energyPhase, one_mul]
  apply selectedTrialS_of_close ha (hw.symm ▸ hp)
  rw [hw, show ‖measuredFlight hR hD hc t g - y‖ = _ from hd, ← hf]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) herr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (settled hR hD hc t f) _).trans ?_
  rw [norm_settled_sub]
  exact add_le_add le_rfl (norm_settled_sub_le hR hD hc hθ hm ht hf)

/-- The scattering phase varies across the beam, but is identical on reflected modes. -/
theorem shellBeam_out_phase (K : Space3) :
    (LongTail.ofShortRange (hardSphere 1 (by norm_num))).outMomenta shellBeam K =
      Complex.exp (-(2 * (‖K‖ : ℂ) * Complex.I)) * shellBeam K := by
  by_cases h : K = 0
  · simp [h, LongTail.outMomenta, LongTail.scatteredMomenta]
  have hk := norm_pos_iff.mpr h
  obtain ⟨n, hn⟩ : ∃ n : Direction, K = ‖K‖ • (n : Space3) :=
    ⟨⟨‖K‖⁻¹ • K, by simp [norm_smul, hk.ne']⟩, by simp [smul_smul, hk.ne']⟩
  have he := hardSphere_outMomenta_radial (R := 1) (θ := shellBeam) (by norm_num)
    (by intro x y hxy; rw [shellBeam, shellBeam, hxy]) hk n
  rwa [← hn, mul_one] at he

/-- A sufficient time in units with radius and kinetic coefficient one.
The input error is absolute in the normalisation of `shellBeam`. -/
theorem transverse_clock {t : ℝ} (ht : 10000000000000 ≤ t) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 2000) :
    let x := sphereMeasurement t g
    0 < branchWeight (volume.restrict transverseRegion) x (fun k => x (swapTransverse k)) ∧
      2 < selectedTrialS transverseRegion swapTransverse x := by
  let S := hardSphere 1 (by norm_num)
  let L := LongTail.ofShortRange S
  let θ := L.outMomenta shellBeam
  have hr := S.core_lt_ofShortRange
  have hd := S.tail_ofShortRange
  have hθ := LongTail.isPacket_outMomenta hr hd shellBeam_isPacket
  have ht' : 0 < t := by linarith
  have hw : 1 / 12500 ≤ ∫ k in transverseRegion, ‖θ k‖ ^ 2 := by
    refine shellBeam_transverse_weight_strong.trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp [θ, L, S, shellBeam_out_phase, Complex.norm_exp]
  apply LongTail.selected_collision_trial hr hd (by norm_num : (0 : ℝ) < 1) (f := shellInput)
    (g := g) (T := swapTransverse) (A := transverseRegion) hθ shellBeam_out_rayBounds
    (LongTail.scatteringOperator_toLp hr hd shellBeam_isPacket) _ (by linarith) ht'
  · have hc : L.settlingRate (S.range + 1) 0 1 (1 / 8) (1 / 2) ≤ 10000000 := by
      rw [show S.range + 1 = 2 by change (1 : ℝ) + 1 = 2; norm_num]
      exact unitSphere_settlingRate_le
    have hu : L.settlingRate (S.range + 1) 0 1 (1 / 8) (1 / 2) * 484 / t ≤ 1 / 2000 :=
      (div_le_iff₀ ht').mpr (by linarith)
    have hn := L.settlingRate_nonneg (S.range + 1) 0 1 (1 / 8) (1 / 2)
    refine (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (div_nonneg
      (mul_nonneg hn (by norm_num : (0 : ℝ) ≤ 484)) ht'.le)) (add_le_add hg hu) 2).trans ?_
    change _ ≤ (∫ k in transverseRegion, ‖θ k‖ ^ 2) / 64
    linarith
  · refine ae_of_all _ fun k => ?_
    rw [shellBeam_out_phase, shellBeam_out_phase, swapTransverse.norm_map, shellBeam_transverse]

end PhyslibColdAtoms.Scattering
