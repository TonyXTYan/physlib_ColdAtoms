/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.HeraldBudget
import PhyslibBellTests.Hybrid

/-!
# Power for three concrete hybrid protocols in calendar time

The alternative draws independent attempts. For a repeater, an attempt
starts with empty memories and ends after one or four link ticks. A flag
means that a corrected pair is ready. Link readiness, storage and swap
success preserve the conditional 97% Werner parameters. The remote
source's heralded law already includes false flags.

These deadlines use the common win floor of 81%. The false-alarm
guarantee for the same evidence statistic is separate and can allow
memory under the local null.
-/

namespace PhyslibBellTests.Hybrid

open MeasureTheory PhyslibQuantumMechanics CHSH PhyslibQuantumOptics HeraldRate
noncomputable section

/-- One prespecified statistic under a local, conditionally uniform
null. The conclusion permits inspection after every attempt. -/
theorem false_alarm {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m}
    {L : Layout} (E : Experiment L F) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : E.Null μ (1/4)) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (Platforms.photon.bet F) (advantage (1/4)) n ω}
      ≤ 1/20 :=
  Platforms.photon.false_alarm E h

/-- Each atom–photon preparation is registered, including all misses. -/
theorem interface_deadline :
    miss 1 Interface.design_valid 1137 ≤ 1/20 := by
  refine (power 1 Interface.design_valid Interface.design_win 1137).trans ?_
  change 20 * rate 1 ^ 1137 ≤ 1/20
  rw [show rate 1 = 4352/4375 by norm_num [rate]]
  exact Platforms.photon.budget

/-- Fraction of all remote-pair attempts receiving a flag. -/
def flag : Set.Icc (0 : ℝ) 1 :=
  ⟨Remote.exampleSetup.success, Remote.exampleSetup.success_mem.1.le,
    Remote.exampleSetup.success_mem.2⟩

/-- False flags count among the remote attempts that start a trial. -/
theorem remote_deadline :
    miss flag Remote.design_valid 11281 ≤ 1/20 := by
  refine (power flag Remote.design_valid Remote.design_win 11281).trans ?_
  rw [show flag.val = 101/1000 from Remote.design_success]
  exact (remote_budget _).mpr le_rfl

/-- Run each of four elementary links for up to four ticks. -/
def stored : Set.Icc (0 : ℝ) 1 :=
  ⟨RepeaterWait.success 4, by rw [RepeaterWait.epoch]; norm_num⟩

/-- Require all four elementary links to succeed on the same tick. -/
def simultaneous : Set.Icc (0 : ℝ) 1 :=
  ⟨RepeaterWait.success 1, by rw [RepeaterWait.single]; norm_num⟩

/-- The same conditional four-link table with and without perfect
storage. Counting only link ticks, 2,879 four-tick epochs use 11,516
ticks. Reset and swap time are excluded. -/
theorem repeater_deadlines :
    miss stored Repeater.design_valid 2879 ≤ 1/20 ∧
    miss simultaneous Repeater.design_valid 35613 ≤ 1/20 ∧
    3 * (4 * 2879) < (35613 : ℕ) := by
  refine ⟨?_, ?_, by norm_num⟩
  · apply (power stored Repeater.design_valid Repeater.design_win 2879).trans
    dsimp only [stored]
    exact (stored_budget 2879).mpr le_rfl
  · apply (power simultaneous Repeater.design_valid Repeater.design_win 35613).trans
    dsimp only [simultaneous]
    exact (single_budget 35613).mpr le_rfl

end
end PhyslibBellTests.Hybrid
