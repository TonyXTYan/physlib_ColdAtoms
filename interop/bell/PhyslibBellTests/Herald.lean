/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CHSHAnytime
import Mathlib.Probability.ConditionalProbability

/-!
# Predictable heralds in a sequential Bell test

## Overview

A slot starts a trial only if its herald is known before the settings.
The stake is zero at idle slots. A register may then contain any measurable
placeholder. At every slot with a positive chance of firing, assume locality
and the setting floor for the law conditioned on the signal. These hypotheses
make the product a test supermartingale under the original law.

## Key results

* `evidence_product` records exactly which factors contribute to the product.
* `anytime` allows a conditional setting floor ℓ below one quarter.
* `anytime_change` uses the gain over constant answers under uniform settings.

## Hypotheses

The signals and stakes may depend on the observed history. No assumption
is made about the herald rate, or about settings or outcomes at idle slots.
Every signalled trial counts, including single and double misses. For
each local setting, the response is measurable from the hidden information
and past. The conditioning argument would not justify discarding a trial
after inspecting its results.
-/

namespace PhyslibBellTests.Herald

open PhyslibQuantumMechanics PhyslibQuantumMechanics.CHSH MeasureTheory Filter
noncomputable section

variable {Ω : Type*} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {F : Filtration ℕ m}
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditioning a probability measure on an event already in the history
leaves the conditional mean unchanged almost surely on that event. -/
theorem cond_on_signal {s : Set Ω} (hH : H ≤ m) (hs : MeasurableSet[H] s)
    (hp : μ s ≠ 0) {X : Ω → ℝ} (hi : Integrable X μ) :
    μ[X | H] =ᵐ[ProbabilityTheory.cond μ s] (ProbabilityTheory.cond μ s)[X | H] := by
  have hf : Integrable X (ProbabilityTheory.cond μ s) :=
    hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr hp)
  have hg : Integrable μ[X | H] (ProbabilityTheory.cond μ s) :=
    integrable_condExp.restrict.smul_measure (ENNReal.inv_ne_top.mpr hp)
  refine ae_eq_condExp_of_forall_setIntegral_eq hH hf (fun _ _ _ => hg.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro t ht _
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    Measure.restrict_restrict (hH t ht), setIntegral_condExp hH hi (ht.inter hs)]

/-- Transfer the local nonpositive drift to the signalled part of the
original probability space, including the case of a null signal. -/
theorem active_drift {s : Set Ω} (hH : H ≤ m) (hs : MeasurableSet[H] s)
    {X : Ω → ℝ} (hi : Integrable X μ)
    (h : μ s ≠ 0 → (ProbabilityTheory.cond μ s)[X | H] ≤ᵐ[ProbabilityTheory.cond μ s] 0) :
    ∀ᵐ ω ∂μ, ω ∈ s → μ[X | H] ω ≤ 0 := by
  apply (ae_restrict_iff' (hH s hs)).mp
  by_cases hp : μ s = 0
  · simp [Measure.restrict_eq_zero.mpr hp]
  have he := (cond_on_signal hH hs hp hi).trans_le (h hp)
  have hd : μ.restrict s ≪ ProbabilityTheory.cond μ s :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top μ s))
  exact he.filter_mono hd.ae_le

/-- Restriction of a local model to a pre-announced event also preserves
the conditional setting floor given the hidden information. -/
theorem local_restrict {s : Set Ω} (hs : MeasurableSet[H] s) (hp : μ s ≠ 0)
    {ℓ : ℝ} {z : Ω → Record} (hz : Measurable z) (hl : LocalAt μ H ℓ z) :
    LocalAt (ProbabilityTheory.cond μ s) H ℓ z := by
  obtain ⟨G, A, B, hH, hG, ha, hb, he, ht⟩ := hl
  let _ := m
  refine ⟨G, A, B, hH, hG, ha, hb,
    he.filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le, ?_⟩
  intro t
  have hi : Integrable (selected t ∘ z) μ := by
    refine Integrable.of_bound ((measurable_of_finite _).comp hz).aestronglyMeasurable 1 ?_
    exact ae_of_all μ fun ω => by simp [selected]; split <;> simp
  filter_upwards [cond_on_signal hG (hH _ hs) hp hi,
    (ht t).filter_mono ProbabilityTheory.cond_absolutelyContinuous.ae_le] with ω hω h₁
  exact h₁.trans_eq hω

variable (R : Run F) (b : Strategy F) (signal : ℕ → Set Ω)
    (hs : ∀ n, MeasurableSet[F n] (signal n)) {X : Record → ℝ} {ℓ c : ℝ}

/-- Use the proposed predictable stake only when this slot starts a trial. -/
def masked : Strategy F := fun i =>
  { value := (signal i).indicator (b i).value
    known := (b i).known.indicator (hs i)
    range := fun ω => by
      by_cases h : ω ∈ signal i
      · rw [Set.indicator_of_mem h]
        exact (b i).range ω
      · rw [Set.indicator_of_notMem h]
        exact ⟨le_rfl, zero_le_one⟩ }

/-- A heralded trial keeps the original multiplier, even on a double miss. -/
theorem factor_active (X : Record → ℝ) {n : ℕ} {ω : Ω} (h : ω ∈ signal n) :
    R.factors (masked b signal hs) X n ω = R.factors b X n ω := by
  simp [Run.factors, masked, Stake.factor, h]

/-- An idle slot contributes one independently of its placeholder record. -/
theorem factor_idle (X : Record → ℝ) {n : ℕ} {ω : Ω} (h : ω ∉ signal n) :
    R.factors (masked b signal hs) X n ω = 1 := by
  simp [Run.factors, masked, Stake.factor, h]

open scoped Classical in
/-- Up to every horizon, the product is exactly over the signalled slots. -/
theorem evidence_product (X : Record → ℝ) (n : ℕ) (ω : Ω) :
    R.evidence (masked b signal hs) X n ω =
      ∏ i ∈ Finset.range n with ω ∈ signal i, R.factors b X i ω := by
  rw [Finset.prod_filter, Run.evidence, capital]
  apply Finset.prod_congr rfl
  intro i _
  split
  · exact factor_active R b signal hs X ‹_›
  · exact factor_idle R b signal hs X ‹_›

/-- If every slot starts a trial the masked product is the original test. -/
theorem evidence_univ (X : Record → ℝ) :
    R.evidence (masked b (fun _ => Set.univ) (fun _ => MeasurableSet.univ)) X =
      R.evidence b X := by
  funext n ω
  simp [Run.evidence, capital, Run.factors, Stake.factor, masked]

/-- The masked factor has conditional mean at most one whenever the
score has nonpositive conditional drift under the law of a live slot. -/
theorem factor_le (hx : ∀ z, |X z| ≤ 1) (n : ℕ)
    (h : μ (signal n) ≠ 0 →
      (ProbabilityTheory.cond μ (signal n))[X ∘ R.read n | F n] ≤ᵐ[
        ProbabilityTheory.cond μ (signal n)] 0) :
    μ[R.factors (masked b signal hs) X n | F n] ≤ᵐ[μ] 1 := by
  have hi : Integrable (X ∘ R.read n) μ := by
    refine Integrable.of_bound ((measurable_of_finite X).comp
      (R.measurable n)).aestronglyMeasurable 1 ?_
    exact ae_of_all μ fun ω => by rw [Real.norm_eq_abs]; exact hx _
  filter_upwards [active_drift (F.le n) (hs n) hi h,
    (masked b signal hs n).cond_factor (F.le n) hi] with ω hω he
  unfold Run.factors
  rw [he]
  apply add_le_of_nonpos_right
  by_cases hw : ω ∈ signal n
  · exact mul_nonpos_of_nonneg_of_nonpos ((masked b signal hs n).range ω).1 (hω hw)
  · simp [masked, hw]

/-- Any bounded score with the stated active-slot drift yields a
supermartingale in calendar time. No lower bound on the firing rate is used. -/
theorem test (hx : ∀ z, |X z| ≤ 1)
    (h : ∀ n, μ (signal n) ≠ 0 →
      (ProbabilityTheory.cond μ (signal n))[X ∘ R.read n | F n] ≤ᵐ[
        ProbabilityTheory.cond μ (signal n)] 0) :
    Supermartingale (R.evidence (masked b signal hs) X) F μ :=
  (R.bounded _ hx).supermartingale (fun n => factor_le R b signal hs hx n (h n))

/-- **Anytime validity for heralded trials.** Locality and the conditional
setting floor are required only on slots that can start a trial. -/
theorem anytime (hℓ : ℓ ∈ Set.Icc (0 : ℝ) (1/4))
    (h : ∀ n, μ (signal n) ≠ 0 →
      LocalAt (ProbabilityTheory.cond μ (signal n)) (F n) ℓ (R.read n)) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ R.evidence (masked b signal hs) (advantage ℓ) n ω} ≤ 1 / c := by
  apply (R.bounded (masked b signal hs) (advantage_abs hℓ)).anytime _ hc
  intro n
  refine factor_le R b signal hs (advantage_abs hℓ) n fun hp => ?_
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hp
  exact (h n hp).cond_advantage_le (R.measurable n)

/-- Under conditionally uniform settings on heralded trials the gain
over constant answers gives the same all-times guarantee. -/
theorem anytime_change
    (h : ∀ n, μ (signal n) ≠ 0 →
      LocalAt (ProbabilityTheory.cond μ (signal n)) (F n) (1/4) (R.read n)) (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ R.evidence (masked b signal hs) change n ω} ≤ 1 / c := by
  apply (R.bounded (masked b signal hs) change_abs).anytime _ hc
  intro n
  refine factor_le R b signal hs change_abs n fun hp => ?_
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hp
  exact (h n hp).fair_change (R.measurable n)

end
end PhyslibBellTests.Herald
