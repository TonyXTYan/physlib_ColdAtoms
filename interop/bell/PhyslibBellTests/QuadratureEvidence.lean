/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.ContinuousVariables
import PhyslibBellTests.HardwareDrift

/-!
# Monitoring the continuous-variable experiments

Fix one test at stake 17/250 and threshold 20. On live slots, a uniform
homodyne experiment remains a valid null even when the calibrated source,
phases and binning rules change with the past. The causal local null
of the event-ready experiment provides a separate sufficient condition.

For power, allow the conditional distribution of the complete record
to be within 3/500 of a parity reference with asymmetric retention. An
independent sequence realises each calibration exactly. Only a missing
pre-choice herald skips a trial.
-/

namespace PhyslibBellTests.Quadratures

open MeasureTheory Filter PhyslibQuantumMechanics CHSH PhyslibQuantumOptics
open CV RecordVariation Platforms
noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω}

/-- Conditional record laws of uniformly chosen homodyne settings with
a history-dependent squeeze, phases and stochastic bins. -/
def Binned (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ r θ φ D G, Hardware.conditional (ProbabilityTheory.cond μ (E.live i))
      (F i) (E.capture.run.read i) ω = law (Homodyne.table r θ φ D G)

/-- Conditional calibration of parity records, permitting drift in
the actual law as well as changes in the reference. -/
def Near (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ p q, Calibrated p q (Hardware.conditional (ProbabilityTheory.cond μ (E.live i))
      (F i) (E.capture.run.read i) ω)

/-- Independent repetitions of the correlated sign example. -/
theorem binned_example :
    let hv : Fine.Valid Homodyne.exampleTable := Homodyne.valid _ _ _ _ _
    Binned (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => hv.records)) := by
  intro hv i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [Hardware.fresh_law hv i] with ω hω
  exact ⟨Homodyne.gain, Homodyne.alice, Homodyne.bob, Homodyne.signBin, Homodyne.signBin, hω⟩

/-- With independent repetitions the discrepancy from the chosen
reference vanishes. This includes the concrete unequal-retention pair. -/
theorem parity_example {p q : Set.Icc (0:ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val) :
    Near (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => (Parity.design_valid p q).records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [Hardware.fresh_law (Parity.design_valid p q) i] with ω hω
  refine ⟨p,q,hp,hq,?_⟩
  change tv (law (Parity.design p q)) (Hardware.conditional _ _ (fun u => u i) ω) ≤ 3/500
  rw [hω]
  norm_num [tv]

private theorem mean_le {P : Fine.Table} (h : P ∈ Fine.localPolytope) :
    mean (law P) (advantage (1/4)) ≤ 0 := by
  have hv := (Fine.local_constraints h).1
  have he : mean (law P) (advantage (1/4)) =
      mean (law P) score - (1 - 1/4) := by
    simp only [mean, advantage, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      mass hv, one_mul]
  rw [he, wins hv]
  linarith [local_win h]

variable [IsProbabilityMeasure μ]

/-- No minimum number or frequency of heralds is needed for this null. -/
theorem homodyne_anytime (h : Binned E μ) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (atom.bet F) (advantage (1/4)) n ω} ≤ 1/20 := by
  have hx := advantage_abs (ℓ := 1/4) (by norm_num)
  apply (E.capture.run.bounded (Herald.masked (atom.bet F) E.live E.known) hx).anytime _
    (by norm_num)
  intro i
  refine Herald.factor_le E.capture.run _ _ _ hx i fun hi => ?_
  let ν := ProbabilityTheory.cond μ (E.live i)
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hi
  filter_upwards [h i hi, Hardware.expand (μ := ν)
    (E.capture.run.measurable i) (F i) (advantage (1/4))] with ω hω hw
  obtain ⟨r,θ,φ,D,G,hg⟩ := hω
  rw [hw, hg]
  exact mean_le (Homodyne.local_table r θ φ D G)

/-- The same evidence process controls false alarms for a causal local
experiment with conditionally uniform choices, beyond the optical model. -/
theorem causal_anytime (h : E.Null μ (1/4)) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (atom.bet F) (advantage (1/4)) n ω} ≤ 1/20 :=
  atom.false_alarm E h

/-- Convert the conditional full-record distance to a live win floor. -/
theorem meets (h : Near E μ) : atom.Meets E μ := by
  intro i hi
  let ν := ProbabilityTheory.cond μ (E.live i)
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hi
  have hx := E.capture.run.measurable i
  filter_upwards [h i hi, Hardware.total (μ := ν) hx (F.le i),
    Hardware.expand (μ := ν) hx (F i) score] with ω hω ht hw
  obtain ⟨p,q,hc⟩ := hω
  rw [hw]
  exact floor hc ht

/-- The chance of missing the threshold throughout 6,939 live trials
is at most 5% under the conditional calibration hypothesis. -/
theorem parity_power (h : Near E μ)
    (ha : ∀ᵐ ω ∂μ, ∃ n, 6939 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (atom.bet F) (advantage (1/4)) 20 6939) ≤ 1/20 :=
  atom.power E (meets E h) ha

end
end PhyslibBellTests.Quadratures
