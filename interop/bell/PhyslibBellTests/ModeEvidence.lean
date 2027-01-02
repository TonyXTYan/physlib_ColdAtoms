/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.ModeReadout
import PhyslibBellTests.HardwareDrift
import PhyslibBellTests.ContinuousVariables

/-!
# Evidence from all recorded mode trials

The reference samples both settings uniformly and keeps every live
record. The alternative allows total variation 3/500 in the conditional
law of the complete record, including the settings. The reference and
the actual law may both change with the past. Only a missing herald
before the settings are chosen skips a trial.

Prespecify the monitor with stake 17/250 and threshold 20. Its power
requires the conditional calibration and enough heralds. The separate
false-alarm guarantee uses conditional local tables with uniform choices,
or the causal null via `PlatformTest.false_alarm`.
-/

namespace PhyslibBellTests.Modes

open MeasureTheory Filter PhyslibQuantumMechanics CHSH RecordVariation Platforms

noncomputable section

section Calibration

variable (D : Setup) {p q : Set.Icc (0 : ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val)
    (hs : 23/10 ≤ Fine.score D.ideal false false)

include hp hq hs

/-- Uniform setting choices for the recorded table before additional drift. -/
theorem Setup.win_floor :
    781/1000 ≤ Settings.uniform.game (D.recorded p q) := by
  rw [Settings.uniform_game (D.valid p q)]
  linarith [D.floor hp hq hs]

/-- Distance from every uniform-setting local model, even with biased
outputs and history-dependent choices of the local table. -/
theorem Setup.separation {P : Fine.Table} (h : P ∈ Fine.localPolytope) :
    31/1000 ≤ tv (RecordVariation.law (D.recorded p q)) (RecordVariation.law P) := by
  have hv := (Fine.local_constraints h).1
  have ht := game_le (mass (D.valid p q)) (mass hv)
  rw [wins (D.valid p q), wins hv] at ht
  linarith [(abs_le.mp ht).2, Quadratures.local_win h, D.win_floor hp hq hs]

/-- The allowance applies to the complete record, including variation
in the probabilities of the four setting pairs. -/
theorem Setup.drift_floor {f : Record → ℝ}
    (hd : tv (RecordVariation.law (D.recorded p q)) f ≤ 3/500) (hf : ∑ z, f z = 1) :
    31/40 ≤ mean f CHSH.score := by
  have ht := (game_le (mass (D.valid p q)) hf).trans hd
  rw [wins (D.valid p q)] at ht
  linarith [(abs_le.mp ht).2, D.win_floor hp hq hs]

/-- Independent repetitions with no missing heralds give an explicit
alternative on which the monitor reaches its power guarantee. -/
theorem Setup.example_power :
    let E := Experiment.every nominal (readStream (measurable_id (α := Record)))
    (Measure.infinitePi (fun _ : ℕ => (D.valid p q).records)).real
      (E.miss (atom.bet _) (advantage (1/4)) 20 6939) ≤ 1/20 :=
  atom.example_power (D.valid p q)
    (le_trans (by norm_num [atom] : atom.floor ≤ 781/1000) (D.win_floor hp hq hs))

end Calibration

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω}

/-- At each live history there is an admissible reference within the
stated radius of the actual conditional record law. -/
def Near (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ (D : Setup) (p q : Set.Icc (0 : ℝ) 1),
      99/100 ≤ p.val ∧ 199/200 ≤ q.val ∧ 23/10 ≤ Fine.score D.ideal false false ∧
      tv (RecordVariation.law (D.recorded p q)) (Hardware.conditional (ProbabilityTheory.cond μ (E.live i))
        (F i) (E.capture.run.read i) ω) ≤ 3/500

/-- Fresh uniform settings and independent repetitions realise the
alternative with zero calibration error. -/
theorem Setup.independent (D : Setup) {p q : Set.Icc (0 : ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val)
    (hs : 23/10 ≤ Fine.score D.ideal false false) :
    Near (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => (D.valid p q).records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [Hardware.fresh_law (D.valid p q) i] with ω hω
  refine ⟨D,p,q,hp,hq,hs,?_⟩
  change tv (RecordVariation.law (D.recorded p q)) (Hardware.conditional _ _ (fun u => u i) ω) ≤ 3/500
  rw [hω]
  norm_num [tv]

/-- A sufficient null given the past and the live herald. The settings
are uniform and the local table can vary with that information. -/
def LocalTables (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ P ∈ Fine.localPolytope, Hardware.conditional (ProbabilityTheory.cond μ (E.live i))
      (F i) (E.capture.run.read i) ω = law P

/-- Every local table gives a concrete independent null, including
mode readouts below the retention threshold. -/
theorem local_independent {P : Fine.Table} (h : P ∈ Fine.localPolytope) :
    LocalTables (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => (Fine.local_constraints h).1.records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [Hardware.fresh_law (Fine.local_constraints h).1 i] with ω hω
  exact ⟨P,h,hω⟩

variable [IsProbabilityMeasure μ]

/-- Transfer conditional calibration to the win floor of the fixed monitor. -/
theorem meets (h : Near E μ) : atom.Meets E μ := by
  intro i hi
  let ν := ProbabilityTheory.cond μ (E.live i)
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hi
  have hx := E.capture.run.measurable i
  filter_upwards [h i hi, Hardware.total (μ := ν) hx (F.le i),
    Hardware.expand (μ := ν) hx (F i) score] with ω hω ht hw
  obtain ⟨D,p,q,hp,hq,hs,hd⟩ := hω
  rw [hw]
  exact D.drift_floor hp hq hs hd ht

/-- Provided 6,939 live trials eventually occur, the probability of
missing the threshold throughout them is at most 5%. -/
theorem power (h : Near E μ)
    (ha : ∀ᵐ ω ∂μ, ∃ n, 6939 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (atom.bet F) (advantage (1/4)) 20 6939) ≤ 1/20 :=
  atom.power E (meets E h) ha

/-- Under the conditional local null the same threshold controls
false alarms at all times, with no lower bound on the herald rate. -/
theorem local_anytime (h : LocalTables E μ) :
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
  obtain ⟨P,hp,he⟩ := hω
  rw [hw, he]
  have hv := (Fine.local_constraints hp).1
  have ha : mean (law P) (advantage (1/4)) = mean (law P) score - (1 - 1/4) := by
    simp only [mean, advantage, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, mass hv, one_mul]
  rw [ha, wins hv]
  change Settings.uniform.game P - (1 - 1/4) ≤ 0
  linarith only [Quadratures.local_win hp]

end
end PhyslibBellTests.Modes
