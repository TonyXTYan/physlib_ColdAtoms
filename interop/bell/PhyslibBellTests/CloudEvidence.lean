/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.CloudDesign
import PhyslibBellTests.ModeEvidence

/-!
# Evidence for a pair of separated clouds

A single binary result per station is recorded on every live trial.
Use the fixed atom monitor with stake 17/250 and threshold 20.
The reference settings are fresh and uniform. The deviation budget is
for the conditional law of both settings and both outputs together.
The null and alternative may depend on the past.

This is a test of station locality. The collective spin monitor has
a different trial score, null and sample budget.
-/

namespace PhyslibBellTests.Cloud

open MeasureTheory Filter PhyslibQuantumMechanics CHSH RecordVariation Platforms
noncomputable section

variable (φ : ℝ)

theorem win_floor : 821/1000 ≤ Settings.uniform.game (reference φ) := by
  rw [Settings.uniform_game (reference_valid φ)]
  linarith [reference_score φ]

/-- Settings are part of the distance, so bias in choices also uses
the drift budget. -/
theorem drift_floor {f : Record → ℝ}
    (hd : tv (law (reference φ)) f ≤ 23/500) (hf : ∑ z, f z = 1) :
    31/40 ≤ mean f CHSH.score := by
  have ht := (game_le (mass (reference_valid φ)) hf).trans hd
  rw [wins (reference_valid φ)] at ht
  linarith [(abs_le.mp ht).2, win_floor φ]

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) {μ : Measure Ω}

/-- The phase can be recalibrated as the source changes. No measured
trial is removed for vacuum, count imbalance or an unusable gate. -/
def Near (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ θ, tv (law (reference θ)) (Hardware.conditional (ProbabilityTheory.cond μ (E.live i))
        (F i) (E.capture.run.read i) ω) ≤ 23/500

/-- A concrete process satisfying the alternative. -/
theorem independent :
    Near (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => (reference_valid φ).records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [Hardware.fresh_law (reference_valid φ) i] with ω hω
  refine ⟨φ, ?_⟩
  change tv (law (reference φ)) (Hardware.conditional _ _ (fun u => u i) ω) ≤ 23/500
  rw [hω]
  norm_num [tv]

/-- A concrete local process at ninety percent efficiency. -/
theorem control_independent :
    Modes.LocalTables (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => (Fine.local_constraints (control_tuned φ)).1.records)) :=
  Modes.local_independent (control_tuned φ)

variable [IsProbabilityMeasure μ]

theorem meets (h : Near E μ) : atom.Meets E μ := by
  intro i hi
  let ν := ProbabilityTheory.cond μ (E.live i)
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hi
  have hx := E.capture.run.measurable i
  filter_upwards [h i hi, Hardware.total (μ := ν) hx (F.le i),
    Hardware.expand (μ := ν) hx (F i) score] with ω hω ht hw
  obtain ⟨θ, hd⟩ := hω
  rw [hw]
  exact drift_floor θ hd ht

/-- At most five percent chance of missing threshold 20 throughout
the first 6,939 live trials, provided those trials arrive almost surely. -/
theorem power (h : Near E μ)
    (ha : ∀ᵐ ω ∂μ, ∃ n, 6939 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (atom.bet F) (advantage (1/4)) 20 6939) ≤ 1/20 :=
  atom.power E (meets E h) ha

/-- The independent alternative has no missing heralds. -/
theorem example_power :
    let E := Experiment.every nominal (readStream (measurable_id (α := Record)))
    (Measure.infinitePi (fun _ : ℕ => (reference_valid φ).records)).real
      (E.miss (atom.bet _) (advantage (1/4)) 20 6939) ≤ 1/20 :=
  atom.example_power (reference_valid φ)
    (le_trans (by norm_num [atom] : atom.floor ≤ 821/1000) (win_floor φ))

/-- Under a conditional local table with fresh uniform settings the
false-alarm bound applies at any stopping time. -/
theorem false_alarm (h : Modes.LocalTables E μ) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (atom.bet F) (advantage (1/4)) n ω} ≤ 1/20 :=
  Modes.local_anytime E h

end
end PhyslibBellTests.Cloud
