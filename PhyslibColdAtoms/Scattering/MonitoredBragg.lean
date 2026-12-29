/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignSource
import PhyslibColdAtoms.Scattering.MonitoredBell
import PhyslibColdAtoms.Scattering.RapidRun

/-!
# Repeated inspections at the single-strip Bragg design

## Overview

Keep the original flight time, calibration, stake and decision threshold.
An observer can stop whenever the running product first reaches 20.
The false-alarm probability is at most 5% under the conditional local
model. By the old product horizon, the probability of missing the given
alternative is also at most 5%.

## Key results

* `StripDesign.rapid_monitored` gives the uniform power guarantee for the
  calibrated family and the crossing guarantee for a local null with memory.
* `StripDesign.monitorExample` fixes nominal pulses, the uniform momentum
  box and the exact shell input.
* `StripDesign.monitorExample_power` gives the numerical monitor for this law.

## Hypotheses

The null has uniform settings given the past and hidden response tables.
The alternative uses independent shots of a common law, one distinguishable
pair per trial, the unit sphere, unit masses, the allowed momentum box, the
shell preparation tolerance, full pulse ladders and independent 85% detection.
The result is for the product rule. No claim about repeated use of a
fixed-sample sign test is made.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory BellLaw
noncomputable section

/-- The stake in the fixed-horizon product test at time 1137.88. -/
def monitorBet : ℝ := 0.0126302284150598

/-- The fixed multiplier is a permissible predictable stake. -/
theorem monitorBet_mem : monitorBet ∈ Set.Icc (0 : ℝ) 1 := by
  norm_num [monitorBet]

/-- The probability of no threshold crossing by the old product horizon
is bounded by the original terminal miss probability. -/
theorem monitored_power (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let Q := earlyLaw (t := 1137.88) (by norm_num) ν p q hs hg
    2 + 0.00000001048660250826 < Q.chsh ∧
    (Measure.infinitePi (fun _ : ℕ => Q.shot)).real
      {u | ∀ i ≤ 724811744430, monitored monitorBet_mem i u < 20} ≤ 1 / 20 := by
  intro Q
  -- Only the alternative half of the previous theorem is needed.
  obtain ⟨_, hex, _, hm⟩ := rapid_trial ν p q hs hg silent silent_local.1
  exact ⟨hex, (Q.monitored_miss monitorBet_mem _).trans hm⟩

/-- The same rule controls false alarms under the conditional local null
and misses under the specified physical alternative. -/
theorem rapid_monitored (μ : Measure (ℕ → Shot)) [IsProbabilityMeasure μ]
    (hl : run.Local μ (1/4)) (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ s ∂ν, short.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let Q := earlyLaw (t := 1137.88) (by norm_num) ν p q hs hg
    μ.real {u | ∃ i, 20 ≤ monitored monitorBet_mem i u} ≤ 1 / 20 ∧
    (Measure.infinitePi (fun _ : ℕ => Q.shot)).real
      {u | ∀ i ≤ 724811744430, monitored monitorBet_mem i u < 20} ≤ 1 / 20 :=
  ⟨monitored_false_alarm μ hl monitorBet_mem, (monitored_power ν p q hs hg).2⟩

/-- A concrete source with variation in all three momentum components.
The two nominal pulses are scanned at the four prescribed phases. -/
def monitorExample : BellLaw :=
  earlyLaw (t := 1137.88) (by norm_num) short.source (.nominal 0) (.nominal 0)
    short.source_allowed (g := shellInput) (by norm_num)

/-- At the nominal calibration, the complete recorded correlation still
violates CHSH and the monitored miss probability is at most five per cent. -/
theorem monitorExample_power :
    2 + 0.00000001048660250826 < monitorExample.chsh ∧
    (Measure.infinitePi (fun _ : ℕ => monitorExample.shot)).real
      {u | ∀ i ≤ 724811744430, monitored monitorBet_mem i u < 20} ≤ 1 / 20 :=
  monitored_power short.source (.nominal 0) (.nominal 0) short.source_allowed
    (g := shellInput) (by norm_num)

end
end PhyslibColdAtoms.Scattering.StripDesign
