/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FlightInterval
import PhyslibColdAtoms.Scattering.StripSensitivity
import PhyslibColdAtoms.Scattering.TunedBell

/-!
# Attaining the minimum with one fixed strip

## Overview

One strip at flight time 8208.8 has phase half-width 0.0256525.
With four suitably chosen auxiliary parameters, 782,312,311,036
pairs suffice. No smaller integer meets the same trial inequality
for any allowed geometry and parameters.

For the largest guaranteed excess use the same physical filter at
time 8616.8931632. The excess floor then lies between
1.009237742745 × 10⁻⁸ and 1.009237742746 × 10⁻⁸, with the upper
limit valid throughout the family. Both plans keep the same total
momentum box and the same four phases as the time 8000 plan.

## Key results

* `StripDesign.trialEstimate` and `StripDesign.signalEstimate`
  certify rational parameters for the two plans.
* `StripDesign.tuned_minimum` gives the least sufficient count
  across the tuned, rounded and long-flight rules.
* `StripDesign.signal_bounds` brackets the best excess floor.
* `StripDesign.tuned_run` and `StripDesign.signal_run` give the
  observed scores and the exact tests on all pairs.

## Hypotheses

One distinguishable pair, unit masses, unit sphere and ℏ = 1.
The common correlated relative shell is accurate to 10⁻⁹ in L².
Any setting-independent source in the allowed box is permitted.
Use coherent local filters, a fixed calibrated pulse per arm scanned
at two phases, full ladders, no further interactions or spontaneous
emission and independent 85% detection. Count misses and rejections.
Choose one time, multiplier and count before collecting independent
identically distributed trials with independent fair settings.
Each testing error is at most 5% against a local hidden-variable
null. Optimality applies only to the stated sufficient inequalities.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set BellLaw
noncomputable section

/-- A single strip attaining the minimum integer count. -/
def trialPlan : StripDesign := atTime 8208.8 (by norm_num)

/-- A single strip approaching the best excess floor to within 10⁻²⁰. -/
def signalPlan : StripDesign := atTime 8616.8931632 (by norm_num)

/-- Four positive parameters and the corresponding conservative bounds
at the minimum-count design. The moment allows a finite decimal bet. -/
def trialEstimate : Tuned trialPlan where
  T := 1.90551471149325
  δ := 0.0001765593212407
  ρ := 0.006699837176979
  z := 0.072130537727623
  v := 0.072130537727623 / (16 * 0.012160087500999)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := ⟨566.66596541, by norm_num, by norm_num [trialPlan, atTime, cubic, flightCost, share]⟩
  mismatch := ⟨4.32423795, by norm_num, by norm_num [trialPlan, atTime, cubic, flightCost, share]⟩
  solo := ⟨31.79776543, by norm_num, by norm_num [trialPlan, atTime, cubic, flightCost, share]⟩
  scan := ⟨0.00939572, by norm_num, by norm_num⟩

/-- Parameters for the slightly longer flight with a higher excess. -/
def signalEstimate : Tuned signalPlan where
  T := 1.9059859622545706
  δ := 0.0001861695660230
  ρ := 0.0066695923462992
  z := 0.0721191988210177
  v := 0.0721191988210177 / (16 * 0.0121567901546465)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := ⟨609.437120457248, by norm_num, by norm_num [signalPlan, atTime, cubic, flightCost, share]⟩
  mismatch := ⟨4.879877100451, by norm_num, by norm_num [signalPlan, atTime, cubic, flightCost, share]⟩
  solo := ⟨34.193588401563, by norm_num, by norm_num [signalPlan, atTime, cubic, flightCost, share]⟩
  scan := ⟨0.009648045553, by norm_num, by norm_num⟩

/-- The minimum-count plan reaches the required threshold. -/
theorem trial_count :
    1536 * trialEstimate.v ≤ 782312311036 * trialEstimate.fraction * trialEstimate.z ^ 2 := by
  norm_num [Tuned.fraction, trialEstimate, trialPlan, atTime, share]

/-- Least sufficient count for any of the three analytic estimates,
including all choices of the four positive tuning parameters. -/
theorem tuned_minimum :
    IsLeast {n : ℕ | ∃ D : StripDesign,
      (D.Eligible ∧ 1536 ≤ (n : ℝ) * D.rate) ∨
      (D.Ready ∧ 1536 ≤ (n : ℝ) * D.shortRate) ∨
      (∃ E : Tuned D, 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2)} 782312311036 := by
  refine ⟨⟨trialPlan, Or.inr (Or.inr ⟨trialEstimate, ?_⟩)⟩, ?_⟩
  · push_cast
    exact trial_count
  · rintro n ⟨D, h | h | ⟨E, hn⟩⟩
    · exact le_trans (by norm_num) (least_count.2 ⟨D, Or.inl h⟩)
    · exact le_trans (by norm_num) (least_count.2 ⟨D, Or.inr h⟩)
    · exact E.count_bound hn

/-- A feasible excess floor and a common upper bound on all such floors. -/
theorem signal_bounds :
    0.00000001009237742745 < signalEstimate.fraction * signalEstimate.z ∧
    ∀ (D : StripDesign) (E : Tuned D), E.fraction * E.z < 0.00000001009237742746 :=
  ⟨by norm_num [Tuned.fraction, signalEstimate, signalPlan, atTime, share],
    fun _ E => E.excess_bound⟩

variable (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
  (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
  (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal)
include hl

private lemma apply_at {t : ℝ} {ht : t ∈ Icc 7500 10000} (E : Tuned (atTime t ht))
    {f e b : ℝ} {n : ℕ} (hf : f ≤ E.fraction) (he : e < E.fraction * E.z)
    (hb : E.bet = b) (hn : 1536 * E.v ≤ (n : ℝ) * E.fraction * E.z ^ 2) :
    let Q := timedLaw ν p q hs hg t ht
    f ≤ short.jointFraction ν (sphereMeasurement t g) ∧
    2 + e < Q.chsh ∧ L.ControlsErrors Q (productReject b n) := by
  have hu := atTime_share t ht
  have hs' : ∀ᵐ s ∂ν, (atTime t ht).Allowed s :=
    hs.mono fun _ h => ((atTime t ht).full_allowed hu).mpr h
  obtain ⟨hj, hc, htest⟩ := E.run ν p q hs' hg L hl hn
  rw [jointFraction, full_selection _ hu] at hj
  rw [timed_eq ν p q hs hg t ht hs', ← hb]
  exact ⟨hf.trans hj, (add_lt_add_right he 2).trans_le hc, htest⟩

/-- At time 8208.8 the minimum count works with any permitted moving
source, using the stated decimal multiplier exactly. -/
theorem tuned_run :
    let Q := timedLaw ν p q hs hg 8208.8 (by norm_num)
    0.000000139905632268226 ≤ short.jointFraction ν (sphereMeasurement 8208.8 g) ∧
    2 + 0.00000001009146848663 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.012160087500999 782312311036) := by
  refine apply_at ν p q hs hg L hl trialEstimate ?_ ?_ ?_ ?_
  · norm_num [Tuned.fraction, trialEstimate, trialPlan, atTime, share]
  · norm_num [Tuned.fraction, trialEstimate, trialPlan, atTime, share]
  · norm_num [Tuned.bet, trialEstimate]
  · push_cast
    exact trial_count

/-- Keep the same filters and source box, and use the time, multiplier
and count for the larger guaranteed excess. -/
theorem signal_run :
    let Q := timedLaw ν p q hs hg 8616.8931632 (by norm_num)
    0.000000139940232177281 ≤ short.jointFraction ν (sphereMeasurement 8616.8931632 g) ∧
    2 + 0.00000001009237742745 < Q.chsh ∧
    L.ControlsErrors Q (productReject 0.0121567901546465 782454025667) := by
  refine apply_at ν p q hs hg L hl signalEstimate ?_ signal_bounds.1 ?_ ?_
  · norm_num [Tuned.fraction, signalEstimate, signalPlan, atTime, share]
  · norm_num [Tuned.bet, signalEstimate]
  · norm_num [Tuned.fraction, signalEstimate, signalPlan, atTime, share]


end
end PhyslibColdAtoms.Scattering.StripDesign
