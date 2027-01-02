/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.PlatformTest
import PhyslibBellTests.Platforms
import PhyslibBellTests.FluorescenceBell
import PhyslibBellTests.Example
import PhyslibQuantumOptics.Sources.PhotonBudget

/-!
# Calibrated monitors with heralding, memory and drifting alternatives

Each test uses one fixed stake, chosen before observation. The null is a
causal model with conditional setting floor 1/4 on heralded trials. For
power the predicted win probability must hold conditionally at each such
trial. The tables below give independent witnesses for those conditions.
A local laboratory circuit still needs a separate argument for locality.
-/

namespace PhyslibBellTests.Platforms

open PhyslibQuantumMechanics CHSH MeasureTheory Filter
open PhyslibQuantumOptics PhotonCHSH

noncomputable section

private theorem blocks {r u : ℝ} {j k : ℕ} (hr : 0 ≤ r)
    (h : r^j ≤ u) (hu : 20 * (u^k * r) ≤ 1/20) : 20 * r^(j*k+1) ≤ 1/20 := by
  rw [pow_succ, pow_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h k) hr)
    (by norm_num : (0 : ℝ) ≤ 20)).trans hu

/-- The ideal game on any of the equivalent tables of `same_law`. -/
def ideal : PlatformTest where
  floor := Settings.uniform.game Circuit.ideal
  stake := 3/10
  trials := 349
  rate := 0.98297
  range := by norm_num
  positive := by norm_num
  moment := Circuit.moment_upper
  budget := blocks (j := 29) (k := 12) (u := 0.60767)
    (by norm_num) (by norm_num) (by norm_num)

/-- A two-wire circuit with decay, Z errors, depolarisation and bit confusion. -/
def noisy : PlatformTest where
  floor := 0.810214
  stake := 1/6
  trials := 1129
  rate := 0.994705
  range := by norm_num
  positive := by norm_num
  moment := by norm_num [Circuit.moment]
  budget := blocks (j := 24) (k := 47) (u := 0.88037)
    (by norm_num) (by norm_num) (by norm_num)

/-- Threshold counters with background after path or polarisation analysis. -/
def photon : PlatformTest where
  floor := 0.81
  stake := 1/6
  trials := 1137
  rate := 4352/4375
  range := by norm_num
  positive := by norm_num
  moment := by norm_num [Circuit.moment]
  budget := PhotonCHSH.budget

/-- Ramsey readout by fluorescence, with score at least 2.2. -/
def atom : PlatformTest where
  floor := 31/40
  stake := 17/250
  trials := 6939
  rate := 964300/965133
  range := by norm_num
  positive := by norm_num
  moment := ScoreBudget.exact_moment.le
  budget := by rw [← ScoreBudget.exact_moment]; exact ScoreBudget.upper

/-- An alternative table is admissible when it is a law with sufficient
uniform-setting game score. The table concerns all recorded outcomes. -/
def Fits (T : PlatformTest) (P : Fine.Table) : Prop :=
  Fine.Valid P ∧ T.floor ≤ Settings.uniform.game P

theorem ideal_fits : Fits ideal Circuit.ideal := ⟨Circuit.valid, le_rfl⟩

theorem noisy_fits : Fits noisy (Circuit.Noise.table Circuit.Noise.sample Circuit.Noise.sample) :=
  ⟨Circuit.Noise.valid _ _, Circuit.Noise.sample_game.1⟩

theorem linear_fits (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.01) (hb : ∀ y, |b y| ≤ 0.015) :
    Fits photon (design.recorded (linear .phiPlus (aliceAngle + a) (bobAngle .phiPlus + b))).cell :=
  ⟨Eberhard.Law.valid _, by rw [optical_game]; exact linear_win a b ha hb⟩

theorem path_fits (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 0.02) (hb : ∀ y, |b y| ≤ 0.03) :
    Fits photon (design.recorded (path (phaseA + a) (phaseB + b))).cell :=
  ⟨Eberhard.Law.valid _, by rw [optical_game]; exact path_win a b ha hb⟩

theorem atom_fits {ε : ℝ} (h : |ε| ≤ 1/5) : Fits atom (Fluorescence.demo ε) := by
  refine ⟨Fluorescence.demo_valid _, ?_⟩
  rw [Settings.uniform_game (Fluorescence.demo_valid _)]
  change 31/40 ≤ _
  linarith [Fluorescence.demo_score h]

/-- A null with memory and a separate alternative give a pair of
non-vacuous witnesses for each calibrated example. -/
theorem certificate {T : PlatformTest} {P : Fine.Table} (h : Fits T P) :
    let D := Experiment.every nominal (readStream (measurable_id (α := Record)))
    memoryLaw.real {ω | ∃ n, 20 ≤ memoryExperiment.evidence
      (T.bet _) (advantage (1/4)) n ω} ≤ 1/20 ∧
    (Measure.infinitePi (fun _ : ℕ => h.1.records)).real
      (D.miss (T.bet _) (advantage (1/4)) 20 T.trials) ≤ 1/20 :=
  ⟨T.false_alarm memoryExperiment memoryExperiment_null, T.example_power h.1 h.2⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At each herald the conditional win probability can come from a
different admissible table. Only the conditional mean needs to agree. -/
def Calibrated (T : PlatformTest) (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ P, Fits T P ∧ (ProbabilityTheory.cond μ (E.live i))[score ∘ E.capture.run.read i | F i] ω =
      Settings.uniform.game P

/-- An actual probability space for any admissible recorded table. -/
theorem calibrated_independent {T : PlatformTest} {P : Fine.Table} (h : Fits T P) :
    Calibrated (Experiment.every nominal (readStream (measurable_id (α := Record)))) T
      (Measure.infinitePi (fun _ : ℕ => h.1.records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [fresh_mean h.1.records i (measurable_of_finite score)] with ω hω
  exact ⟨P, h, hω.trans h.1.records_score⟩

omit [IsProbabilityMeasure μ] in
theorem meets {T : PlatformTest} (h : Calibrated E T μ) : T.Meets E μ := by
  intro i hp
  filter_upwards [h i hp] with ω hω
  obtain ⟨P,hP,he⟩ := hω
  exact he.symm ▸ hP.2

/-- This allows history-dependent error parameters within the stated
tolerances. The number of elapsed slots can itself be random. -/
theorem drift {T : PlatformTest} (h : Calibrated E T μ)
    (ha : ∀ᵐ ω ∂μ, ∃ n, T.trials ≤ Herald.count E.live n ω) :
    μ.real (E.miss (T.bet F) (advantage (1/4)) 20 T.trials) ≤ 1/20 :=
  T.power E (meets E h) ha

/-- The Ramsey phase error may vary with the history, inside the
calibration interval at each live slot. Neither the delay law nor the
conditional phase error has to be independent between trials. -/
theorem fluorescence_drift
    (h : ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
      ∃ ε : ℝ, |ε| ≤ 1/5 ∧
        (ProbabilityTheory.cond μ (E.live i))[score ∘ E.capture.run.read i | F i] ω =
        Settings.uniform.game (Fluorescence.demo ε))
    (ha : ∀ᵐ ω ∂μ, ∃ n, 6939 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (atom.bet F) (advantage (1/4)) 20 6939) ≤ 1/20 := by
  apply drift E (T := atom) _ ha
  intro i hi
  filter_upwards [h i hi] with ω hω
  obtain ⟨ε,he,hp⟩ := hω
  exact ⟨_, atom_fits he, hp⟩

end
end PhyslibBellTests.Platforms
