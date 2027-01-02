/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.PlatformExamples

/-!
# Counting attempts in a heralded experiment

On the alternative, each independent attempt produces either an idle
slot or a full uniform-setting record distributed according to the
heralded table. The herald rate and the score of that table enter the
power bound separately. There is no need to assume a deterministic
number of successful heralds before the deadline.

The evidence computed here agrees pathwise with the registered
experiment. False-alarm control still requires its separate causal
null and a herald announced before either setting choice.
-/

namespace PhyslibBellTests.HeraldRate

open MeasureTheory PhyslibQuantumMechanics CHSH
noncomputable section

/-- A complete record if the trial starts, otherwise an idle slot. -/
abbrev Slot := Option Record

local instance : MeasurableSpace Slot := ⊤
local instance : MeasurableSingletonClass Slot := ⟨fun _ => trivial⟩

/-- A missing detection on a heralded trial is already encoded in the
record. Only an absent herald has unit multiplier. -/
def factor (z : Slot) : ℝ := z.elim 1 (fun a => 1 + 1/6 * advantage (1/4) a)

/-- The process is a function of the entries of the public register. -/
theorem entries {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℕ m} {L : Layout}
    (E : Experiment L F) (n : ℕ) (ω : Ω) :
    E.evidence (Platforms.photon.bet F) (advantage (1/4)) n ω =
      capital (fun i u => factor (u i)) n (fun i => (E.entry i ω).map Prod.snd) := by
  rw [E.evidence_entries]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  cases E.entry i ω <;> rfl

variable (s : Set.Icc (0 : ℝ) 1) {P : Fine.Table} (h : Fine.Valid P)

/-- Generate the flag first, then draw a record only on success. -/
def law : Measure Slot :=
  ENNReal.ofReal (1-s.val) • Measure.dirac none +
  ENNReal.ofReal s.val • h.records.map some

instance probability : IsProbabilityMeasure (law s h) where
  measure_univ := by
    simp only [law, add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_finite some) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr s.property.2) s.property.1]
    simp

/-- The chance of each recorded cell per attempt includes the herald
rate, even for records where both detectors were silent. -/
theorem cell (x y a b : Bool) :
    (law s h).real {some ((x,y),a,b)} = s.val * (P x y a b / 4) := by
  rw [Measure.real, law, add_apply, smul_apply, smul_apply,
    Measure.map_apply (measurable_of_finite some) (measurableSet_singleton _)]
  simp [Set.preimage, ENNReal.toReal_mul, ENNReal.toReal_ofReal s.property.1,
    ← h.records_atom, Measure.real]

/-- Mean reciprocal factor per attempt. -/
theorem reciprocal :
    (∫ a, (factor a)⁻¹ ∂law s h) =
      1 - s.val + s.val * Circuit.moment (Settings.uniform.game P) (1/6) := by
  rw [law, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_map (measurable_of_finite some).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr s.property.2), ENNReal.toReal_ofReal s.property.1,
    smul_eq_mul, smul_eq_mul, ← h.reciprocal]
  simp [factor]

private theorem lower (z : Slot) : 5/6 ≤ factor z := by
  cases z with
  | none => norm_num [factor]
  | some z =>
    exact (by norm_num : (5:ℝ)/6 ≤ 1 - 1/6).trans
      (factor_lower (advantage_abs (ℓ := 1/4) (by norm_num)) (by norm_num) z)

/-- The floor of 81% on the win probability gives a live reciprocal
moment at most 4352/4375, with the remainder of the time spent idle. -/
def rate (p : ℝ) : ℝ := 1 - p * (23/4375)

/-- Probability of missing the threshold for the entire first n attempts. -/
def miss (n : ℕ) : ℝ :=
  (Measure.infinitePi (fun _ : ℕ => law s h)).real
    {ω | ∀ i ≤ n, capital (fun j u => factor (u j)) i ω < 20}

/-- Independent attempts with a fresh pre-choice herald. The registered
outcomes within each pair may be arbitrarily correlated. -/
theorem power (hwin : 81/100 ≤ Settings.uniform.game P) (n : ℕ) :
    miss s h n ≤ 20 * rate s.val ^ n := by
  have hm := measurable_of_finite (fun z => (factor z)⁻¹)
  have hp (z) : 0 < factor z := lt_of_lt_of_le (by norm_num) (lower z)
  have hr : 0 ≤ rate s.val := by unfold rate; linarith [s.property.2]
  refine miss_by (F := past Slot) (by norm_num) hr (fun i ω => hp (ω i))
    ⟨fun i => hm.comp (past_measurable (Nat.lt_succ_self i)),
     fun i ω => (inv_pos.mpr (hp (ω i))).le, (5/6)⁻¹, fun i ω => ?_⟩ (fun i => ?_) n
  · simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (lower (ω i))
  · filter_upwards [fresh_mean (law s h) i hm] with ω hω
    refine hω.le.trans ?_
    rw [reciprocal]
    have hm' : Circuit.moment (Settings.uniform.game P) (1/6) ≤ 4352/4375 := by
      unfold Circuit.moment
      linarith
    unfold rate
    linarith [mul_le_mul_of_nonneg_left hm' s.property.1]

end
end PhyslibBellTests.HeraldRate
