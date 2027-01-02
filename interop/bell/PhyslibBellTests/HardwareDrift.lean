/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Hardware
import PhyslibBellTests.RecordVariation

/-!
# A common monitoring guarantee under conditional calibration errors

Compare the actual joint law of settings and outputs at each herald,
given the past, with the model for that trial. Either side can change
with the history. The comparison concerns probability laws before
sampling, never a selection of favourable trials.

* `calibrated_power` needs no deviation from the family and uses the
  1137-trial monitor. The family already includes physical noise.
* `robust_power` allows total variation 7/200 and uses 6939 trials.
* `independent` supplies explicit witnesses for both hypotheses.

Choose one monitor in advance. Its separate false-alarm bound requires
the conditional uniform local null of `PlatformTest.false_alarm`. A
bound on deviations under the alternative does not imply this null.
-/

namespace PhyslibBellTests.Hardware

open MeasureTheory Filter PhyslibQuantumMechanics CHSH RecordVariation Platforms

noncomputable section

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration ℕ m} {L : Layout} (E : Experiment L F)

/-- Point masses of the complete record given the information H. -/
def conditional (ν : Measure Ω) (H : MeasurableSpace Ω) (X : Ω → Record)
    (ω : Ω) (z : Record) : ℝ :=
  ν[fun u => if X u = z then (1:ℝ) else 0 | H] ω

/-- Integrate any function on the finite record using its conditional masses. -/
theorem expand [IsProbabilityMeasure μ] {X : Ω → Record}
    (hx : Measurable[m] X) (H : MeasurableSpace Ω) (f : Record → ℝ) :
    ∀ᵐ ω ∂μ, μ[f ∘ X | H] ω = mean (conditional (m := m) μ H X ω) f := by
  let D (z : Record) (u : Ω) := if X u = z then (1:ℝ) else 0
  have hi (z : Record) : Integrable (D z) μ := by
    have h : MeasurableSet[m] {u | X u = z} := hx (measurableSet_singleton z)
    convert (integrable_const (μ := μ) (1:ℝ)).indicator h using 1
    ext u
    simp [D, Set.indicator]
  have he : f ∘ X = ∑ z, f z • D z := by
    funext u
    simp [Finset.sum_apply, D]
  have hs : ∀ᵐ ω ∂μ, ∀ z, μ[f z • D z | H] ω = f z * μ[D z | H] ω :=
    ae_all_iff.mpr fun z => condExp_smul (f z) (D z) H
  rw [he]
  filter_upwards [hs, condExp_finsetSum (μ := μ) (s := Finset.univ)
    (f := fun z => f z • D z) (fun z _ => (hi z).smul _) H] with ω hω hsum
  rw [hsum, Finset.sum_apply, mean]
  exact Finset.sum_congr rfl fun z _ => (hω z).trans (mul_comm _ _)

/-- The conditional masses sum to one almost surely. -/
theorem total [IsProbabilityMeasure μ] {X : Ω → Record}
    (hx : Measurable[m] X) {H : MeasurableSpace Ω} (h : H ≤ m) :
    ∀ᵐ ω ∂μ, ∑ z, conditional (m := m) μ H X ω z = 1 := by
  filter_upwards [expand (m := m) (μ := μ) hx H (fun _ => 1)] with ω hω
  simpa [mean, Function.comp_def, condExp_const h] using hω.symm

/-- On every live slot the conditional joint record law has a member
of the hardware family within radius r. This includes the setting law. -/
def Near (μ : Measure Ω) (r : ℝ) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    ∃ P, Model P ∧ tv (law P) (conditional (ProbabilityTheory.cond μ (E.live i))
      (F i) (E.capture.run.read i) ω) ≤ r

/-- A stream of fresh uniform-setting records has its specified
conditional law at each time, including both output bits. -/
theorem fresh_law {P : Fine.Table} (hv : Fine.Valid P) (i : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => hv.records)),
      conditional (Measure.infinitePi (fun _ : ℕ => hv.records)) (past Record i)
        (fun u => u i) ω = law P := by
  let ν := hv.records
  let D (z t : Record) := if t = z then (1:ℝ) else 0
  suffices hf : ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => ν)), ∀ z : Record,
      conditional (Measure.infinitePi (fun _ : ℕ => ν)) (past Record i)
        (fun u => u i) ω z = law P z from hf.mono fun _ h => funext h
  apply ae_all_iff.mpr
  rintro ⟨⟨x,y⟩,a,b⟩
  filter_upwards [fresh_mean ν i (measurable_of_finite (D ((x,y),a,b)))] with ω hω
  refine hω.trans ?_
  simp [integral_fintype Integrable.of_finite, D, ν, hv.records_atom, law]

/-- Independent uniform repetition of any design realises radius zero.
The always-live, encoded example uses the model bits as its records. -/
theorem independent {P : Fine.Table} (h : Model P) {r : ℝ} (hr : 0 ≤ r) :
    Near (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => (fits h).1.records)) r := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [fresh_law (fits h).1 i] with ω hω
  refine ⟨P,h,?_⟩
  change tv (law P) (conditional _ _ (fun u => u i) ω) ≤ r
  rw [hω]
  simpa [tv] using hr

variable [IsProbabilityMeasure μ]

/-- Transfers a complete-record calibration radius into a conditional
win floor. The guarantee is pointwise in history up to null events. -/
theorem meets {T : PlatformTest} {r : ℝ} (h : Near E μ r) (ht : T.floor ≤ 0.81 - r) :
    T.Meets E μ := by
  intro i hi
  let ν := ProbabilityTheory.cond μ (E.live i)
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hi
  have hx := E.capture.run.measurable i
  filter_upwards [h i hi, total (μ := ν) hx (F.le i),
    expand (μ := ν) hx (F i) score] with ω hω hm hw
  obtain ⟨P,hp,hd⟩ := hω
  have hg : 0.81 ≤ Settings.uniform.game P := (fits hp).2
  have he := (abs_le.mp ((game_le (mass (fits hp).1) hm).trans hd)).2
  rw [wins (fits hp).1] at he
  rw [hw]
  linarith

/-- Nominal family, stake 1/6, conditional win floor 0.81. -/
theorem calibrated_power (h : Near E μ 0)
    (ha : ∀ᵐ ω ∂μ, ∃ n, 1137 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (photon.bet F) (advantage (1/4)) 20 1137) ≤ 1/20 :=
  photon.power E (meets E h (by norm_num [photon])) ha

/-- At most 3.5 percentage points of conditional game probability
lost to additional drift. Prespecify stake 17/250. -/
theorem robust_power (h : Near E μ (7/200))
    (ha : ∀ᵐ ω ∂μ, ∃ n, 6939 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (atom.bet F) (advantage (1/4)) 20 6939) ≤ 1/20 :=
  atom.power E (meets E h (by norm_num [atom])) ha

end
end PhyslibBellTests.Hardware
