/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.OpticalDrift
import PhyslibBellTests.ScoreBudget

/-!
# One monitored test for different sources

A design specifies a conditional win floor, constant stake and trial
budget. Under a local causal null the ever-crossing bound uses only
conditional setting uniformity. Under the alternative the source may
change after each herald as long as it preserves the win floor given
the past. No common calibration or sample space is assumed between
the two hypotheses.
-/

namespace PhyslibBellTests

open MeasureTheory Filter PhyslibQuantumMechanics CHSH

noncomputable section

/-- One prespecified test of the uniform-setting game. The threshold is 20. -/
structure PlatformTest where
  floor : ℝ
  stake : ℝ
  trials : ℕ
  rate : ℝ
  range : stake ∈ Set.Ico (0 : ℝ) 1
  positive : 0 < rate
  moment : Circuit.moment floor stake ≤ rate
  budget : 20 * rate ^ trials ≤ 1 / 20

namespace PlatformTest

variable (T : PlatformTest) {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {L : Layout} (E : Experiment L F) {μ : Measure Ω}

/-- Same bet on every live trial. The herald masks the remaining slots. -/
def bet (F : Filtration ℕ m) : Strategy F :=
  constantStake F T.stake ⟨T.range.1, T.range.2.le⟩

/-- Given a live slot, condition further on the entire pre-choice history. -/
def Meets (μ : Measure Ω) : Prop :=
  ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
    T.floor ≤ (ProbabilityTheory.cond μ (E.live i))[score ∘ E.capture.run.read i | F i] ω

/-- A valid table sampled with fresh uniform choices and independent
repetitions is a concrete instance of the conditional hypothesis. -/
theorem independent {p : Fine.Table} (h : Fine.Valid p) (hp : T.floor ≤ Settings.uniform.game p) :
    T.Meets (Experiment.every nominal (readStream (measurable_id (α := Record))))
      (Measure.infinitePi (fun _ : ℕ => h.records)) := by
  intro i _
  simp only [Experiment.every, run_encode, ProbabilityTheory.cond_univ]
  filter_upwards [fresh_mean h.records i (measurable_of_finite score)] with ω hω
  rw [h.records_score] at hω
  exact hp.trans hω.symm.le

private theorem antitone : Antitone (fun p => Circuit.moment p T.stake) := by
  intro p q hp
  have hh : 0 < 1 - 3 * T.stake / 4 := by linarith [T.range.2]
  have h : (1 + T.stake / 4)⁻¹ ≤ (1 - 3 * T.stake / 4)⁻¹ :=
    inv_anti₀ hh (by linarith [T.range.1])
  dsimp only [Circuit.moment]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h)]

private theorem affine [IsProbabilityMeasure μ] {H : MeasurableSpace Ω}
    (hle : H ≤ m) {z : Ω → Record} (hz : Measurable[m] z) :
    μ[fun ω => (1 + T.stake * advantage (1/4) (z ω))⁻¹ | H] =ᵐ[μ]
      fun ω => Circuit.moment (μ[score ∘ z | H] ω) T.stake := by
  let g := (1 + T.stake / 4)⁻¹
  let l := (1 - 3 * T.stake / 4)⁻¹
  have hi : Integrable (score ∘ z) μ := by
    refine Integrable.of_bound ((measurable_of_finite score).comp hz).aestronglyMeasurable 1 ?_
    exact ae_of_all μ fun ω => by
      rw [Function.comp_apply, Real.norm_of_nonneg (score_mem _).1]
      exact (score_mem _).2
  have he : (fun ω => (1 + T.stake * advantage (1/4) (z ω))⁻¹) =
      (fun _ => l) + (g-l) • (score ∘ z) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      advantage, score, g, l]
    split <;> ring_nf
  rw [he]
  filter_upwards [condExp_add (integrable_const l) (hi.smul (g-l)) H,
    condExp_smul (μ := μ) (g-l) (score ∘ z) H] with ω h₁ h₂
  rw [h₁, Pi.add_apply, condExp_const hle, h₂, Pi.smul_apply, smul_eq_mul]
  unfold Circuit.moment
  dsimp only [g,l]
  ring

variable [IsProbabilityMeasure μ]

theorem reciprocal (h : T.Meets E μ) :
    Herald.Reciprocal E.capture.run (T.bet F) E.live μ (advantage (1/4)) T.rate := by
  intro i hp
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hp
  filter_upwards [h i hp, T.affine (μ := ProbabilityTheory.cond μ (E.live i))
    (F.le i) (E.capture.run.measurable i)] with ω hw he
  exact he.le.trans ((T.antitone hw).trans T.moment)

/-- All stopping rules for one fixed monitor share this error budget. -/
theorem false_alarm (h : E.Null μ (1/4)) :
    μ.real {ω | ∃ n, 20 ≤ E.evidence (T.bet F) (advantage (1/4)) n ω} ≤ 1/20 :=
  E.anytime _ (by norm_num) h (by norm_num)

/-- Sufficient live count provided those heralds eventually arrive. -/
theorem power (h : T.Meets E μ)
    (ha : ∀ᵐ ω ∂μ, ∃ n, T.trials ≤ Herald.count E.live n ω) :
    μ.real (E.miss (T.bet F) (advantage (1/4)) 20 T.trials) ≤ 1/20 := by
  refine le_trans ?_ T.budget
  exact Herald.stopped_power E.capture.run _ E.live E.known
    (advantage_abs (ℓ := 1/4) (by norm_num)) T.range.2 (fun _ _ _ => le_rfl)
    T.positive (T.reciprocal E h) (by norm_num) _ ha

/-- A finite deadline includes the probability of insufficient heralds. -/
theorem calendar (h : T.Meets E μ) (n : ℕ) :
    μ.real {ω | ∀ i ≤ n, E.evidence (T.bet F) (advantage (1/4)) i ω < 20} ≤
      μ.real {ω | Herald.count E.live n ω < T.trials} + 1/20 := by
  refine le_trans ?_ (add_le_add le_rfl T.budget)
  exact Herald.calendar_power E.capture.run _ E.live E.known
    (advantage_abs (ℓ := 1/4) (by norm_num)) T.range.2 (fun _ _ _ => le_rfl)
    T.positive (T.reciprocal E h) (by norm_num) _ n

/-- The conditional guarantee is inhabited on an always-live experiment
with the table's exact uniform record law. -/
theorem example_power {p : Fine.Table} (h : Fine.Valid p)
    (hp : T.floor ≤ Settings.uniform.game p) :
    let D := Experiment.every nominal (readStream (measurable_id (α := Record)))
    (Measure.infinitePi (fun _ : ℕ => h.records)).real
      (D.miss (T.bet _) (advantage (1/4)) 20 T.trials) ≤ 1/20 := by
  intro D
  apply T.power D (T.independent h hp)
  refine ae_of_all _ fun ω => ⟨T.trials, ?_⟩
  have hcount (n : ℕ) : Herald.count D.live n ω = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Herald.count_active _ (show ω ∈ D.live n from Set.mem_univ _), ih]
  exact (hcount _).symm.le

end PlatformTest

end
end PhyslibBellTests
