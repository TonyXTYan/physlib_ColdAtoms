/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Active
import PhyslibBellTests.HeraldPower
import PhyslibQuantumOptics.Sources.OpticalEvidence

/-!
# Optical power from a conditional win probability

## Overview

With a stake of 1/26, the optical evidence multiplies by 105/104 on
a CHSH win and 101/104 on a loss. Its reciprocal is affine and decreasing
in the win indicator. A lower bound on the chance of winning each live
trial therefore gives an upper bound on the mean reciprocal multiplier,
even with memory. Idle slots leave the product unchanged.

## Key results

* `reciprocal` derives the one-step bound from the optical win floor.
* `stopped` bounds the chance of missing threshold 20 by herald 21,745.
* `calendar` adds the risk of too few heralds by a fixed deadline.
* `lower_tail` controls a fall to 20 or below at or after that count.
* `independent_floor` verifies the assumption for the noisy optical source.

## Hypotheses

Under the alternative, condition on the current herald and all information
available before the settings. The win probability must then be at least
that of the Eberhard example, including missed detections. An average win
rate over the entire run would not suffice. The five per cent bound by
the target count assumes that many heralds eventually arrive. The local
null used for false-alarm control is a separate hypothesis.
-/

namespace PhyslibBellTests.OpticalDrift

open MeasureTheory Filter PhyslibQuantumMechanics.CHSH PhyslibQuantumOptics.Eberhard

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω}

/-- Each heralded trial has conditional win probability at least
2445551059/3200000000, given the whole history before the settings. -/
def WinFloor (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    exampleLaw.winProb ≤
      (ProbabilityTheory.cond μ (E.live i))[score ∘ E.capture.run.read i | F i] ω

/-- The conditional expected reciprocal is an affine decreasing function
of the conditional win probability for this particular stake. -/
theorem conditional_reciprocal [IsProbabilityMeasure μ] {H : MeasurableSpace Ω}
    (hH : H ≤ m) {z : Ω → Record} (hz : Measurable[m] z) :
    μ[fun ω => (1 + (1/26 : ℝ) * advantage (1/4) (z ω))⁻¹ | H] =ᵐ[μ]
      fun ω => 104/101 - (416/10605) * μ[score ∘ z | H] ω := by
  let _ := m
  have hi : Integrable (score ∘ z) μ := by
    refine Integrable.of_bound ((measurable_of_finite score).comp hz).aestronglyMeasurable 1 ?_
    exact ae_of_all μ fun ω => by
      rw [Function.comp_apply, Real.norm_of_nonneg (score_mem _).1]
      exact (score_mem _).2
  have he : (fun ω => (1 + (1/26 : ℝ) * advantage (1/4) (z ω))⁻¹) =
      (fun _ => (104/101 : ℝ)) - (416/10605 : ℝ) • (score ∘ z) := by
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, advantage, score]
    split <;> norm_num
  rw [he]
  filter_upwards [condExp_sub (integrable_const (104/101 : ℝ)) (hi.smul (416/10605 : ℝ)) H,
    condExp_smul (μ := μ) (416/10605 : ℝ) (score ∘ z) H] with ω hω he'
  rw [hω, Pi.sub_apply, condExp_const hH, he', Pi.smul_apply, smul_eq_mul]

/-- On each live slot the conditional mean reciprocal is bounded by the
same rational number as for independent repetitions of the optical law. -/
theorem reciprocal [IsProbabilityMeasure μ] (h : WinFloor E μ) :
    Herald.Reciprocal E.capture.run (constantStake F (1/26) (by norm_num)) E.live μ
      (advantage (1/4)) (151458262319/151500000000) := by
  intro i hp
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hp
  filter_upwards [h i hp, conditional_reciprocal (μ := ProbabilityTheory.cond μ (E.live i))
    (F.le i) (E.capture.run.measurable i)] with ω hw he
  refine he.le.trans ?_
  rw [example_exact] at hw
  linarith only [hw]

variable [IsProbabilityMeasure μ]

/-- A missed rejection by herald 21,745 has probability at most five
per cent if enough heralds arrive almost surely. Their arrival times
and the detector outcomes may depend on past trials. -/
theorem stopped (h : WinFloor E μ)
    (hreach : ∀ᵐ ω ∂μ, ∃ n, 21745 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (constantStake F (1/26) (by norm_num)) (advantage (1/4)) 20 21745) ≤
      1/20 := by
  refine le_trans ?_ example_budget
  exact Herald.stopped_power E.capture.run _ E.live E.known
    (advantage_abs (ℓ := 1/4) (by norm_num)) (d := 1/26) (by norm_num)
    (fun _ _ _ => le_rfl) (by norm_num) (reciprocal E h) (by norm_num) _ hreach

/-- By calendar slot n, the probability of missing threshold 20 is at
most five per cent plus the chance of fewer than 21,745 heralds. -/
theorem calendar (h : WinFloor E μ) (n : ℕ) :
    μ.real {ω | ∀ i ≤ n, E.evidence (constantStake F (1/26) (by norm_num))
      (advantage (1/4)) i ω < 20} ≤
      μ.real {ω | Herald.count E.live n ω < 21745} + 1/20 := by
  refine le_trans ?_ (add_le_add le_rfl example_budget)
  exact Herald.calendar_power E.capture.run _ E.live E.known
    (advantage_abs (ℓ := 1/4) (by norm_num)) (d := 1/26) (by norm_num)
    (fun _ _ _ => le_rfl) (by norm_num) (reciprocal E h) (by norm_num) _ n

/-- The probability of ever being at or below 20 with at least 21,745
heralds is at most five per cent. This includes paths that previously
exceeded 20 and requires no eventual arrival assumption. -/
theorem lower_tail (h : WinFloor E μ) :
    μ.real {ω | ∃ n, 21745 ≤ Herald.count E.live n ω ∧
      E.evidence (constantStake F (1/26) (by norm_num)) (advantage (1/4)) n ω ≤ 20} ≤
      1/20 := by
  refine le_trans ?_ example_budget
  exact Herald.lower_tail E.capture.run _ E.live E.known
    (advantage_abs (ℓ := 1/4) (by norm_num)) (d := 1/26) (by norm_num)
    (fun _ _ _ => le_rfl) (by norm_num) (reciprocal E h) (by norm_num) _

/-- Independent repetitions of the noisy optical example attain the
required win floor at every step of an always-live experiment. -/
theorem independent_floor :
    WinFloor (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => exampleLaw.records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [fresh_mean exampleLaw.records i (measurable_of_finite score)] with ω hω
  rw [Law.records_score] at hω
  exact hω.symm.le

end
end PhyslibBellTests.OpticalDrift
