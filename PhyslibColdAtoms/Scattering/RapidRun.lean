/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidWindow
import PhyslibColdAtoms.Scattering.TunedRun

/-!
# Joint design with the sharper finite-flight bound

## Overview

One strip with phase half-width 0.003555875 at time 1137.88 attains
the least sufficient integer of 724,811,744,430 incident pairs.
The permitted shear of total momentum is 1.25 × 10⁻⁸. For a slightly
larger guaranteed CHSH excess use time 1166.16 with the same physical
selection. The excess floor then reaches the best bound in this family
to within 1.2 × 10⁻²⁰.

## Key results

* `StripDesign.rapid_minimum` gives the least integer across the four
  analytic rules, including the two choices of local error allowance.
* `StripDesign.rapid_signal_bounds` brackets the best excess floor.
* `StripDesign.rapid_trial` and `StripDesign.rapid_signal` certify the
  two fixed tests, including all misses and rejections.
* `StripDesign.window_run` uses the same test for every fixed time
  in [1000,2000].

## Hypotheses

The optimisation covers positive flight times, centred symmetric
turns, common phase half-width at most 0.3 and full detuning feasibility.
Use the correlated shell within 10⁻⁹ in L², one distinguishable pair,
unit masses, unit hard sphere and ℏ = 1. The source is independent of
settings and supported in the specified box. Coherent local filters,
common calibrated drive per arm, full square-pulse ladders without further
interactions or emission, and independent 85% detection. Pick one time,
multiplier and count in advance. Under either hypothesis the trials are
independent and identically distributed with independent fair settings.
Each error probability is at most 5% against the local hidden-variable
null. The counts measure the chosen sufficient inequalities only.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw
noncomputable section

/-- One strip attaining the least sufficient integer count. -/
def rapidTrialPlan : StripDesign := earlyAt 1137.88 (by norm_num)

private lemma rapidTrial_cost : rapidTrialPlan.rapid.cost ≤ 0.00000001695757036556 :=
  early_cost (t := 1137.88) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- Four rational parameters at time 1137.88. -/
def rapidTrialEstimate : Tuned rapidTrialPlan rapidTrialPlan.rapid where
  T := 1.91188586673279
  δ := 0.00000282575578944
  ρ := 0.006297646579739
  z := 0.074705048375436
  v := 0.074705048375436 / (16 * 0.0126302284150598)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := by
    refine ⟨10618.15761, by norm_num, ?_⟩
    linarith only [rapidTrial_cost]
  mismatch := by
    refine ⟨11.62122423, by norm_num, ?_⟩
    rw [show rapidTrialPlan.width = 1137.88 / 320000 by rfl]
    linarith only [rapidTrial_cost]
  solo := by
    refine ⟨594.83129761, by norm_num, ?_⟩
    linarith only [rapidTrial_cost]
  scan := ⟨0.0011886454, by norm_num, by norm_num⟩

/-- The same physical selection at a slightly later time. -/
def rapidSignalPlan : StripDesign := earlyAt 1166.16 (by norm_num)

private lemma rapidSignal_cost : rapidSignalPlan.rapid.cost ≤ 0.00000001455976580225 :=
  early_cost (t := 1166.16) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- Four rational parameters at time 1166.16. -/
def rapidSignalEstimate : Tuned rapidSignalPlan rapidSignalPlan.rapid where
  T := 1.9119122969910565
  δ := 0.00000291761462954
  ρ := 0.00629600817276940
  z := 0.0747043041917898
  v := 0.0747043041917898 / (16 * 0.0126300860810854)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := by
    refine ⟨11459.26568152895, by norm_num, ?_⟩
    linarith only [rapidSignal_cost]
  mismatch := by
    refine ⟨12.840626682143, by norm_num, ?_⟩
    rw [show rapidSignalPlan.width = 1166.16 / 320000 by rfl]
    linarith only [rapidSignal_cost]
  solo := by
    refine ⟨641.945901640509, by norm_num, ?_⟩
    linarith only [rapidSignal_cost]
  scan := ⟨0.001207810959, by norm_num, by norm_num⟩

/-- The stated integer meets the inequality for the exhibited plan. -/
theorem rapid_count :
    1536 * rapidTrialEstimate.v ≤
      724811744430 * rapidTrialEstimate.fraction * rapidTrialEstimate.z ^ 2 := by
  norm_num [Tuned.fraction, rapidTrialEstimate, rapidTrialPlan, earlyAt, share]

/-- The least sufficient count among all designs and all four rules.
The inverse-cubic and inverse seventh power allowances correspond
to separate choices in the tuned rule. -/
theorem rapid_minimum :
    IsLeast {n : ℕ | ∃ D : StripDesign,
      ((D.Eligible ∧ 1536 ≤ (n : ℝ) * D.rate) ∨
       (D.Ready ∧ 1536 ≤ (n : ℝ) * D.shortRate) ∨
       (∃ E : Tuned D, 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2)) ∨
      (∃ E : Tuned D D.rapid, 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2)} 724811744430 := by
  refine ⟨⟨rapidTrialPlan, Or.inr ⟨rapidTrialEstimate, ?_⟩⟩, ?_⟩
  · push_cast
    exact rapid_count
  · rintro n ⟨D, h | ⟨E, hn⟩⟩
    · exact le_trans (by norm_num) (tuned_minimum.2 ⟨D, h⟩)
    · exact E.rapid_count_bound hn

/-- Bracket the best all-pair excess floor under the new estimate. -/
theorem rapid_signal_bounds :
    0.00000001048664301192 < rapidSignalEstimate.fraction * rapidSignalEstimate.z ∧
    ∀ (D : StripDesign) (E : Tuned D D.rapid),
      E.fraction * E.z < 0.000000010486643011932 :=
  ⟨by norm_num [Tuned.fraction, rapidSignalEstimate, rapidSignalPlan, earlyAt, share],
    fun _ E => E.rapid_excess_bound⟩

variable (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
  (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
  (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal)
include hl

private lemma run_early {t : ℝ} {ht : t ∈ Icc 1000 2000}
    (E : Tuned (earlyAt t ht) (earlyAt t ht).rapid)
    {f e b : ℝ} {n : ℕ} (hf : f ≤ E.fraction) (he : e < E.fraction * E.z)
    (hb : E.bet = b) (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) :
    let Q := earlyLaw ht ν p q hs hg
    f ≤ short.jointFraction ν (sphereMeasurement t g) ∧
    2 + e < Q.chsh ∧ L.ControlsErrors Q (productReject b n) := by
  have hs' : ∀ᵐ s ∂ν, (earlyAt t ht).Allowed s :=
    hs.mono fun _ h => ((early_filter ht).2 _).mpr h
  obtain ⟨hj, hc, htest⟩ := E.run ν p q hs' hg L hl hn
  rw [jointFraction, (early_filter ht).1] at hj
  rw [earlyLaw_eq ht ν p q hs hg hs', ← hb]
  exact ⟨hf.trans hj, (add_lt_add_right he 2).trans_le hc, htest⟩

/-- The least sufficient count, attained with one fixed physical strip. -/
theorem rapid_trial :
    let Q := earlyLaw (t := 1137.88) (by norm_num) ν p q hs hg
    0.000000140373411654389 ≤ short.jointFraction ν (sphereMeasurement 1137.88 g) ∧
    2 + 0.00000001048660250826 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.0126302284150598 724811744430) := by
  refine run_early ν p q hs hg L hl rapidTrialEstimate ?_ ?_ ?_ ?_
  · norm_num [Tuned.fraction, rapidTrialEstimate, rapidTrialPlan, earlyAt, share]
  · norm_num [Tuned.fraction, rapidTrialEstimate, rapidTrialPlan, earlyAt, share]
  · norm_num [Tuned.bet, rapidTrialEstimate]
  · push_cast
    exact rapid_count

/-- At the same physical width and a slightly later time the excess
is within 1.2 × 10⁻²⁰ of the best floor under this estimate. -/
theorem rapid_signal :
    let Q := earlyLaw (t := 1166.16) (by norm_num) ν p q hs hg
    0.000000140375352201986 ≤ short.jointFraction ν (sphereMeasurement 1166.16 g) ∧
    2 + 0.00000001048664301192 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.0126300860810854 724817113104) := by
  refine run_early ν p q hs hg L hl rapidSignalEstimate ?_ rapid_signal_bounds.1 ?_ ?_
  · norm_num [Tuned.fraction, rapidSignalEstimate, rapidSignalPlan, earlyAt, share]
  · norm_num [Tuned.bet, rapidSignalEstimate]
  · norm_num [Tuned.fraction, rapidSignalEstimate, rapidSignalPlan, earlyAt, share]

/-- One multiplier and count for any fixed time between 1000 and 2000,
using the same filters, pulse settings and total momentum box. -/
theorem window_run {t : ℝ} (ht : t ∈ Icc 1000 2000) :
    let Q := earlyLaw ht ν p q hs hg
    0.00000014035 ≤ short.jointFraction ν (sphereMeasurement t g) ∧
    2 + 0.000000010458 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.01259 730000000000) := by
  refine run_early ν p q hs hg L hl (windowEstimate ht) ?_ ?_ ?_ ?_
  all_goals norm_num [Tuned.fraction, Tuned.bet, windowEstimate, wideEstimate, early_share]


end
end PhyslibColdAtoms.Scattering.StripDesign
