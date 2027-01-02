/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CollisionParity
import PhyslibColdAtoms.Scattering.HardSphereRate

/-!
# A sufficient time for a hard-sphere packet

## Overview

The unit hard sphere scatters the finite-width radial beam `shellBeam`. In the
units where the kinetic phase is `exp(-i t |K|²)`, the measured momenta after
removing this phase are within `3.872 × 10¹⁰ / t` in relative L² norm of the
asymptotic state. The estimate is conservative. It uses the largest of the bounds
on two derivatives, the same in every direction and over the entire band.

## Key results

* `shellBeam_settling` gives a relative error at every positive time.
* `hardSphere_clock` gives an entirely numerical sufficient time. For
  `t ≥ 310000000000` the relative error is at most `1/8`. The actual
  finite-time momentum measurement gives `S > 2`, including a neighbourhood
  of incoming states that need not have inversion symmetry.
* `shellBeam_trial_all_times` separates this settling estimate from the
  violation itself. Inversion symmetry suffices at every time even with
  a relative input perturbation of up to `1/7`.

## Hypotheses

The relative momentum state describes one pair at fixed total momentum.
Analysers pair `K` with `-K` in opposite half-spaces with phases `(0, π/2)`
and `(3π/4, 5π/4)`. Detection is independent with equal efficiency 85%.
A missed atom gets `+1`. The nominal incident wave already has even parity.
The result neither attributes entanglement generation to the collision nor
gives the earliest possible violation.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

/-- The initial relative momentum state. Its scale cancels from the trial probabilities. -/
noncomputable def shellInput : SquareIntegrable := shellBeam_isPacket.memLp.toLp shellBeam

/-- The finite-time relative momentum of a state incident on a unit hard sphere. -/
noncomputable def sphereMeasurement (t : ℝ) (g : SquareIntegrable) : SquareIntegrable :=
  let S := hardSphere 1 (by norm_num)
  LongTail.measuredFlight S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) t g

/-- Distance between the nominal packet and the asymptotic packet in the frame
that removes the free phase. -/
noncomputable def shellDistance (t : ℝ) : ℝ :=
  let S := hardSphere 1 (by norm_num)
  ‖LongTail.settled S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) t shellInput -
    LongTail.scatteringOperator S.core_lt_ofShortRange S.tail_ofShortRange shellInput‖

/-- A lower bound on the amplitude scale of the incident beam. -/
lemma shellInput_lower : 1 / 8 ≤ ‖shellInput‖ := by
  have h : ‖shellInput‖ ^ 2 = ∫ K, ‖shellBeam K‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [shellBeam_isPacket.memLp.coeFn_toLp] with K hK
    simp only [shellInput, hK]
  nlinarith [norm_nonneg shellInput, shellBeam_weight_lower]

/-- The inverse-time bound has no unknown constants. The time unit sets
the sphere radius and the kinetic coefficient to one. -/
theorem shellBeam_settling {t : ℝ} (ht : 0 < t) :
    shellDistance t / ‖shellInput‖ ≤ 38720000000 / t := by
  let S := hardSphere 1 (by norm_num)
  have hr := S.core_lt_ofShortRange
  have hd := S.tail_ofShortRange
  have hb := LongTail.norm_settled_sub_le hr hd (by norm_num : (0 : ℝ) < 1)
    (LongTail.isPacket_outMomenta hr hd shellBeam_isPacket) shellBeam_out_rayBounds ht
    (LongTail.scatteringOperator_toLp hr hd shellBeam_isPacket)
  have hC : (LongTail.ofShortRange S).settlingRate (S.range + 1) 0 1 (1 / 8) (1 / 2) ≤
      10000000 := by
    rw [show S.range + 1 = 2 by change (1 : ℝ) + 1 = 2; norm_num]
    exact unitSphere_settlingRate_le
  have hb' : shellDistance t ≤ 10000000 * 484 / t := hb.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (by norm_num : (0 : ℝ) ≤ 484)) ht.le)
  have hn := shellInput_lower
  rw [div_le_div_iff₀ (by linarith : 0 < ‖shellInput‖) ht]
  linarith [(le_div_iff₀ ht).mp hb']

/-- The time to settle is not needed to see a violation for this beam.
The incident state already has inversion symmetry. -/
theorem shellBeam_trial_all_times (t : ℝ) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ ‖shellInput‖ / 7) :
    2 < oppositeTrialS (sphereMeasurement t g) := by
  let S := hardSphere 1 (by norm_num)
  apply LongTail.even_trial_all_times S.core_lt_ofShortRange S.tail_ofShortRange
    (by norm_num : (0 : ℝ) < 1) t _ (by linarith [shellInput_lower]) hg
  have hp := Measure.measurePreserving_neg (volume : Measure Space3)
  have h := shellBeam_isPacket.memLp.coeFn_toLp
  filter_upwards [hp.quasiMeasurePreserving.ae h, h] with K a b
  exact a.trans ((shellBeam_even K).trans b.symm)

/-- The nominal packet is within an eighth of its final momenta by this time.
Every nearby incoming state, even if asymmetric, gives a violation. The second
conclusion uses parity of the nominal input alone. -/
theorem hardSphere_clock {t : ℝ} (ht : 310000000000 ≤ t) :
    shellDistance t ≤ ‖shellInput‖ / 8 ∧
      ∀ g : SquareIntegrable, ‖g - shellInput‖ ≤ ‖shellInput‖ / 7 →
        2 < oppositeTrialS (sphereMeasurement t g) := by
  have ht' : 0 < t := by linarith
  have hn : 0 < ‖shellInput‖ := by linarith [shellInput_lower]
  have h := (shellBeam_settling ht').trans (show 38720000000 / t ≤ 1 / 8 from
    (div_le_iff₀ ht').mpr (by linarith))
  exact ⟨by linarith [(div_le_iff₀ hn).mp h], fun _ hg => shellBeam_trial_all_times t hg⟩

end PhyslibColdAtoms.Scattering
