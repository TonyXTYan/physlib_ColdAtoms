/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Delay
import PhyslibBellTests.Example
import PhyslibColdAtoms.Scattering.MonitoredBragg
import PhyslibQuantumOptics.Sources.OpticalEvidence

/-!
# Two event-ready Bell certificates

Use the same registered outcomes in the null and alternative parts of
each test. Both use threshold 20. The optical rule uses win advantage,
whereas the Bragg rule subtracts the result for two constant answers.

* `optical_certificate` and `bragg_certificate` pair a false-alarm
  guarantee under a causal null with a miss guarantee under a specified
  alternative. The two probability spaces need not coincide.
* `optical_example` and `bragg_example` instantiate the null with a
  shared-memory strategy and the alternative with a randomly delayed
  sequence of calibrated records.
* `both_monitors` budgets the type I error for trying both rules.

The miss bounds are in live trials. Only the last examples assume exactly
one trial per pair of calendar slots. Both examples use the nominal timing
model as a witness. The dimensions of a real apparatus must be checked
independently of the source calculation.
-/

namespace PhyslibBellTests

open MeasureTheory PhyslibQuantumMechanics.CHSH
open PhyslibQuantumOptics.Eberhard
open PhyslibColdAtoms.Scattering PhyslibColdAtoms.Scattering.StripDesign

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {L : Layout} {F : Filtration ℕ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (E : Experiment L F)

/-- The optical monitor stakes 1/26 on the win advantage on every live slot. -/
def opticalBet (F : Filtration ℕ m) : Strategy F := constantStake F (1/26) (by norm_num)

/-- The Bragg monitor keeps the fixed product test's stake at flight time 1137.88. -/
def braggBet (F : Filtration ℕ m) : Strategy F := constantStake F monitorBet monitorBet_mem

/-- A single stream may be examined with either score under the same
uniform conditional null. If the observer may report whichever crosses
first, a threshold of 40 for each gives an overall five per cent bound. -/
theorem both_monitors (h : E.Null μ (1/4)) :
    μ.real ({ω | ∃ n, 40 ≤ E.evidence (opticalBet F) (advantage (1/4)) n ω} ∪
      {ω | ∃ n, 40 ≤ E.evidence (braggBet F) change n ω}) ≤ 1/20 := by
  refine (measureReal_union_le _ _).trans ((add_le_add
    (E.anytime (opticalBet F) (by norm_num) h (by norm_num : (0 : ℝ) < 40))
    (E.anytime_change (braggBet F) h (by norm_num : (0 : ℝ) < 40))).trans ?_)
  norm_num

variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {F' : Filtration ℕ m'} {L' : Layout}
    {ν : Measure Ω'} (D : Experiment L' F')

/-- Ratio 1/3, unequal efficiencies 95% and 90% and independent backgrounds.
All 21,745 live settings and outcomes count, including missed photons. -/
theorem optical_power
    (rep : D.Repeats ν id exampleLaw.records 21745) :
    ν.real (D.miss (opticalBet F') (advantage (1/4)) 20 21745) ≤ 1/20 := by
  rw [opticalBet, D.miss_eq measurable_id rep]
  exact example_miss

/-- A uniform momentum box, nominal Bragg pulses and the shell input at
flight time 1137.88. Each herald means one incident distinguishable pair.
The count is the original fixed product horizon. -/
theorem bragg_power
    (rep : D.Repeats ν BellLaw.record monitorExample.shot 724811744430) :
    ν.real (D.miss (braggBet F') change 20 724811744430) ≤ 1/20 := by
  rw [braggBet, D.miss_eq (measurable_of_finite BellLaw.record) rep]
  exact monitorExample_power.2

/-- For one prespecified optical test, false alarms at any time and misses
by the certified count are each bounded by five per cent under their
respective laws. Only the alternative assumes independent active records. -/
theorem optical_certificate (h : E.Null μ (1/4))
    (rep : D.Repeats ν id exampleLaw.records 21745) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (opticalBet F) (advantage (1/4)) n ω} ≤ 1/20 ∧
    ν.real (D.miss (opticalBet F') (advantage (1/4)) 20 21745) ≤ 1/20 :=
  ⟨E.anytime _ (by norm_num) h (by norm_num), optical_power D rep⟩

/-- The prespecified Bragg product has the same two error guarantees,
using change from two constant positive outputs. -/
theorem bragg_certificate (h : E.Null μ (1/4))
    (rep : D.Repeats ν BellLaw.record monitorExample.shot 724811744430) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (braggBet F) change n ω} ≤ 1/20 ∧
    ν.real (D.miss (braggBet F') change 20 724811744430) ≤ 1/20 :=
  ⟨E.anytime_change _ h (by norm_num), bragg_power D rep⟩

/-- The optical example uses the shared-memory null and a random delay
on the alternative. Exactly 21,745 records arrive within 43,490 slots. -/
theorem optical_example :
    let hg := measurable_id (α := Record)
    memoryLaw.real {ω | ∃ n,
      20 ≤ memoryExperiment.evidence (opticalBet _) (advantage (1/4)) n ω} ≤ 1/20 ∧
    (Delay.law exampleLaw.records).real {ω | ∀ n ≤ 43490,
      (Delay.experiment hg).evidence (opticalBet _) (advantage (1/4)) n ω < 20} ≤ 1/20 := by
  intro hg
  have h := optical_certificate memoryExperiment (Delay.experiment hg) memoryExperiment_null
    (Delay.repeats exampleLaw.records hg 21745)
  refine ⟨h.1, ?_⟩
  rw [show 43490 = 2 * (21745 : ℕ) by norm_num, opticalBet, Delay.calendar_miss]
  exact h.2

/-- The same timing protocol gives 724,811,744,430 incident pairs
within 1,449,623,488,860 calendar slots. This is a bound for the
Bragg product with its original stake and detection assumptions. -/
theorem bragg_example :
    let hg := measurable_of_finite BellLaw.record
    memoryLaw.real {ω | ∃ n,
      20 ≤ memoryExperiment.evidence (braggBet _) change n ω} ≤ 1/20 ∧
    (Delay.law monitorExample.shot).real {ω | ∀ n ≤ 1449623488860,
      (Delay.experiment hg).evidence (braggBet _) change n ω < 20} ≤ 1/20 := by
  intro hg
  have h := bragg_certificate memoryExperiment (Delay.experiment hg) memoryExperiment_null
    (Delay.repeats monitorExample.shot hg 724811744430)
  refine ⟨h.1, ?_⟩
  rw [show 1449623488860 = 2 * (724811744430 : ℕ) by norm_num, braggBet, Delay.calendar_miss]
  exact h.2

end
end PhyslibBellTests
