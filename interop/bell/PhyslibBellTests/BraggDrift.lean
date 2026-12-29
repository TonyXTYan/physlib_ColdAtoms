/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Applications
import PhyslibBellTests.HeraldPower

/-!
# Bragg power with a changing source

## Overview

At flight time 1137.88 the single-strip design gives a uniform upper
bound on the mean reciprocal multiplier. The CHSH excess controls the
first moment of the score change and the fourth correlation controls
its second moment. Both use the same seen fraction. Bounding that
fraction from below removes the unknown momentum law from the rate.

## Key results

* `one_step` proves the rate for every allowed calibration.
* `budget` converts the rate to a five per cent bound in 724,811,744,430 trials.
* `stopped` and `calendar` apply it at a given herald count and slot count.
* `independent_example` verifies the conditional hypothesis for nominal pulses.

## Hypotheses

The one-shot comparison family uses one distinguishable pair, unit
masses and sphere radius, ℏ = 1, the prescribed momentum box, relative
input within 10⁻⁹ of the shell in L², the specified filters and calibrated
pulses, independent uniform settings and independent 85% detection. All
incident pairs count, including rejections and misses. Given the past
and the herald, the mean reciprocal must be at most that of some such
law. This assumption allows a different comparison law for each history.
It is separate from the local null for false alarms.
-/

namespace PhyslibBellTests.BraggDrift

open MeasureTheory Filter PhyslibQuantumMechanics.CHSH
open PhyslibColdAtoms.Scattering PhyslibColdAtoms.Scattering.StripDesign

noncomputable section

/-- A common upper bound on the mean reciprocal, independent of the
allowed input, calibrated pulses and distribution of total momentum. -/
def rate : ℝ := 1 - 6 / 724811744430

/-- The rate is strictly between zero and one. -/
theorem rate_mem : rate ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [rate]

/-- Mean reciprocal of the multiplier for the actual binary readout,
including every failure to detect one or both atoms. -/
def moment (Q : BellLaw) : ℝ :=
  ∫ s, (1 + monitorBet * change (BellLaw.record s))⁻¹ ∂Q.shot

private lemma stake_identity :
    16 * monitorBet * rapidTrialEstimate.v = rapidTrialEstimate.z := by
  norm_num [monitorBet, rapidTrialEstimate]

private lemma rate_of_fraction {u : ℝ} (hu : rapidTrialEstimate.fraction ≤ u) :
    1 - monitorBet^2 * (rapidTrialEstimate.v * u) ≤ rate := by
  have hv : 0 < rapidTrialEstimate.v := by norm_num [rapidTrialEstimate]
  have hn := rapid_count
  rw [← stake_identity] at hn
  apply sub_le_sub_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hv.le)
    (sq_nonneg monitorBet))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 724811744430)]
  apply le_of_mul_le_mul_right _ hv
  linarith only [hn]

private lemma of_scores (Q : BellLaw) {u : ℝ} (hu : rapidTrialEstimate.fraction ≤ u)
    (hz : 2 + rapidTrialEstimate.z * u ≤ Q.chsh)
    (hc : 1 - 4 * (rapidTrialEstimate.v + rapidTrialEstimate.z / 8) * u ≤
      clickProduct (Q.cell true true)) :
    moment Q ≤ rate := by
  unfold moment
  simp_rw [BellLaw.record_change]
  refine le_trans (Q.reciprocal_mean_le (by norm_num [monitorBet])
    (by norm_num [monitorBet]) ?_ ?_) (rate_of_fraction hu)
  · rw [BellLaw.change_mean]
    linarith only [hz, congrArg (fun x : ℝ => x * u) stake_identity]
  · have h := Q.change_moments
    rw [BellLaw.change_mean] at h
    linarith only [h, hc, hz]

/-- Uniform one-step calibration at time 1137.88. No assumption about
how successive shots are related enters this inequality. -/
theorem one_step (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    moment (earlyLaw (t := 1137.88) (by norm_num) ν p q hs hg) ≤ rate := by
  have ht : (1137.88 : ℝ) ∈ Set.Icc 1000 2000 := by norm_num
  have hs' : ∀ᵐ s ∂ν, rapidTrialPlan.Allowed s :=
    hs.mono fun _ h => ((early_filter ht).2 _).mpr h
  obtain ⟨_, _, hu, hz, hc⟩ := rapidTrialEstimate.scores ν p q hs' hg
  rw [earlyLaw_eq ht ν p q hs hg hs']
  exact of_scores _ hu hz hc

private lemma exponential_bound (n : ℕ) (hn : 6 < (n : ℝ)) :
    20 * (1 - 6 / (n : ℝ))^n ≤ 1 / 20 := by
  have hp : 0 < (n : ℝ) := lt_trans (by norm_num : (0 : ℝ) < 6) hn
  have hr : 0 ≤ 1 - 6 / (n : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hn.le hp.le)
  have he : 1 - 6 / (n : ℝ) ≤ Real.exp (-(6 / (n : ℝ))) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(6 / (n : ℝ)))
  have h := pow_le_pow_left₀ hr he n
  rw [← Real.exp_nat_mul, show (n : ℝ) * -(6 / (n : ℝ)) = -3 + -3 by field_simp; ring,
    Real.exp_add] at h
  have h₁ := mul_self_le_mul_self (Real.exp_pos _).le BellLaw.exp_neg_three.le
  linarith only [h, h₁]

/-- The chosen stake and count give the same five per cent budget for
every law in the one-shot family. -/
theorem budget : 20 * rate ^ 724811744430 ≤ 1 / 20 := by
  have h := exponential_bound 724811744430 (by norm_num)
  push_cast at h
  exact h

/-- Membership of the calibrated one-incident-pair family. The momentum
distribution, incoming relative state and two pulse calibrations may vary. -/
def Calibrated (Q : BellLaw) : Prop :=
  ∃ (ν : Measure Space3) (_ : IsProbabilityMeasure ν) (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, short.Allowed s) (g : SquareIntegrable)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000),
      Q = earlyLaw (t := 1137.88) (by norm_num) ν p q hs hg

/-- Every member of the comparison family gives the common rate. -/
theorem Calibrated.bound {Q : BellLaw} (h : Calibrated Q) : moment Q ≤ rate := by
  obtain ⟨ν, hν, p, q, hs, g, hg, rfl⟩ := h
  exact one_step ν p q hs hg

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω}

/-- Given a herald and the observed history, the next conditional mean
reciprocal is at most the one-shot mean for some calibrated law. The
comparison is pointwise almost surely, so the chosen law can depend on
both the slot and the past. No law is required on idle slots. -/
def Dominated (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ Q : BellLaw, Calibrated Q ∧ (ProbabilityTheory.cond μ (E.live i))[
      (E.capture.run.factors (braggBet F) change i)⁻¹ | F i] ω ≤ moment Q

/-- The history-dependent comparisons imply a single conditional bound
on the actual recorded evidence, uniform in the slot. -/
theorem reciprocal (h : Dominated E μ) :
    Herald.Reciprocal E.capture.run (braggBet F) E.live μ change rate := by
  intro i hp
  filter_upwards [h i hp] with ω hω
  obtain ⟨Q, hQ, hi⟩ := hω
  exact hi.trans hQ.bound

variable [IsProbabilityMeasure μ]

/-- Missing threshold 20 by 724,811,744,430 heralds has probability at
most five per cent if that many heralds arrive almost surely. -/
theorem stopped (h : Dominated E μ)
    (hreach : ∀ᵐ ω ∂μ, ∃ n, 724811744430 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (braggBet F) change 20 724811744430) ≤ 1/20 := by
  refine le_trans ?_ budget
  exact Herald.stopped_power E.capture.run _ E.live E.known change_abs
    (d := monitorBet) (by norm_num [monitorBet]) (fun _ _ _ => le_rfl)
    rate_mem.1 (reciprocal E h) (by norm_num) _ hreach

/-- At a fixed deadline add the chance of too few incident pairs.
No lower bound on the herald rate is required. -/
theorem calendar (h : Dominated E μ) (n : ℕ) :
    μ.real {ω | ∀ i ≤ n, E.evidence (braggBet F) change i ω < 20} ≤
      μ.real {ω | Herald.count E.live n ω < 724811744430} + 1/20 := by
  refine le_trans ?_ (add_le_add le_rfl budget)
  exact Herald.calendar_power E.capture.run _ E.live E.known change_abs
    (d := monitorBet) (by norm_num [monitorBet]) (fun _ _ _ => le_rfl)
    rate_mem.1 (reciprocal E h) (by norm_num) _ n

/-- The probability of ever being at or below 20 with at least
724,811,744,430 heralds is at most five per cent. This also covers a
later fall below threshold and does not require eventual arrival. -/
theorem lower_tail (h : Dominated E μ) :
    μ.real {ω | ∃ n, 724811744430 ≤ Herald.count E.live n ω ∧
      E.evidence (braggBet F) change n ω ≤ 20} ≤ 1/20 := by
  refine le_trans ?_ budget
  exact Herald.lower_tail E.capture.run _ E.live E.known change_abs
    (d := monitorBet) (by norm_num [monitorBet]) (fun _ _ _ => le_rfl)
    ⟨rate_mem.1, rate_mem.2.le⟩ (reciprocal E h) (by norm_num) _

/-- Independent repetitions of any one calibrated law satisfy the
conditional comparison with that same law on every trial. -/
theorem independent {Q : BellLaw} (hQ : Calibrated Q) :
    Dominated (Experiment.every nominal BellLaw.run)
      (Measure.infinitePi (fun _ : ℕ => Q.shot)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [fresh_mean Q.shot i (measurable_of_finite
    (fun s => (1 + monitorBet * change (BellLaw.record s))⁻¹))] with ω hω
  exact ⟨Q, hQ, hω.le⟩

/-- The nominal pulses, uniform momentum box and exact shell input
give a concrete always-live example of the conditional alternative. -/
theorem independent_example :
    Dominated (Experiment.every nominal BellLaw.run)
      (Measure.infinitePi (fun _ : ℕ => monitorExample.shot)) :=
  independent ⟨short.source, inferInstance, .nominal 0, .nominal 0,
    short.source_allowed, shellInput, by norm_num, rfl⟩

end
end PhyslibBellTests.BraggDrift
