/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.Herald
import PhyslibQuantumMechanics.Nonlocality.CHSHPower

/-!
# Power by number of heralds

## Overview

Ignore idle slots when numbering the accepted signals. For a fixed
stake the calendar-time product at any prefix is exactly the product
from the corresponding number of records in the active stream. Up to a
given active-trial count the two tests therefore cross precisely together,
provided that many heralds arrive.

## Key results

* `evidence_count` equates the products on each path.
* `miss_eq` transfers any fixed-count power calculation to a random schedule.
* `iid_power` uses one reciprocal expectation under independent active records.

## Hypotheses

Each signalled slot must carry the next record of the stream, including
all misses. For the equality of probabilities, the requested active count
must eventually be reached almost surely. Independence is only used in
the last specialisation, for the active stream. No independence of delays
from earlier data or lower bound on the firing rate is needed. There is
no conclusion about the elapsed time until the requested count is reached.
-/

namespace PhyslibBellTests.Herald

open PhyslibQuantumMechanics PhyslibQuantumMechanics.CHSH MeasureTheory Filter
noncomputable section

variable {Ω : Type*}

/-- Number of signalled slots with index strictly less than n. -/
def count (signal : ℕ → Set Ω) : ℕ → Ω → ℕ
  | 0, _ => 0
  | n+1, ω => count signal n ω + (signal n).indicator (fun _ => 1) ω

/-- At time zero no slots have been inspected. -/
@[simp] theorem count_zero (signal : ℕ → Set Ω) (ω : Ω) : count signal 0 ω = 0 := rfl

/-- Each signalled slot increases the active count by exactly one. -/
theorem count_active (signal : ℕ → Set Ω) {n : ℕ} {ω : Ω} (h : ω ∈ signal n) :
    count signal (n+1) ω = count signal n ω + 1 := by
  rw [count, Set.indicator_of_mem h]

/-- Empty slots leave the active count unchanged. -/
theorem count_idle (signal : ℕ → Set Ω) {n : ℕ} {ω : Ω} (h : ω ∉ signal n) :
    count signal (n+1) ω = count signal n ω := by
  rw [count, Set.indicator_of_notMem h, add_zero]

/-- An active count cannot be skipped. -/
theorem count_hit (signal : ℕ → Set Ω) {ω : Ω} {k n : ℕ}
    (h : k ≤ count signal n ω) : ∃ i ≤ n, count signal i ω = k := by
  induction n with
  | zero => exact ⟨0, le_rfl, (Nat.eq_zero_of_le_zero h).symm⟩
  | succ n ih =>
    by_cases hk : k ≤ count signal n ω
    · obtain ⟨i, hi, he⟩ := ih hk
      exact ⟨i, hi.trans (Nat.le_succ n), he⟩
    · by_cases hw : ω ∈ signal n
      · rw [count_active signal hw] at h
        exact ⟨n+1, le_rfl, (count_active signal hw).trans (le_antisymm (Nat.lt_of_not_ge hk) h)⟩
      · rw [count_idle signal hw] at h
        exact (hk h).elim

variable [m : MeasurableSpace Ω] {F : Filtration ℕ m} {μ : Measure Ω}
    {α : Type*} [MeasurableSpace α] {g : α → Record} {b c r : ℝ}
    (R : Run F) (signal : ℕ → Set Ω) (hs : ∀ n, MeasurableSet[F n] (signal n))

include hs in
/-- The active count is itself observable from the current history. -/
theorem count_known (n : ℕ) : Measurable[F n] (count signal n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.mono (F.mono (Nat.le_succ n)) le_rfl).add
      ((measurable_const.indicator (hs n)).mono (F.mono (Nat.le_succ n)) le_rfl)

variable (hg : Measurable g) (X : Record → ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1)

/-- A pathwise change of clock for the product. The record at the
first live slot reads input zero, irrespective of the number of preceding
idle slots. The stake is the same constant on both clocks. -/
theorem evidence_count {ω : Ω} {w : ℕ → α}
    (hread : ∀ i, ω ∈ signal i → R.read i ω = g (w (count signal i ω))) (n : ℕ) :
    R.evidence (masked (constantStake F b hb) signal hs) X n ω =
      (readStream hg).evidence (constantStake (past α) b hb) X (count signal n ω) w := by
  unfold Run.evidence
  induction n with
  | zero => simp
  | succ n ih =>
    rw [capital_succ, Pi.mul_apply, ih]
    by_cases hw : ω ∈ signal n
    · rw [count_active signal hw, capital_succ, Pi.mul_apply, factor_active R _ signal hs X hw]
      congr 1
      simp only [Run.factors, Stake.factor, Function.comp_apply, hread n hw]
      rfl
    · rw [count_idle signal hw, factor_idle R _ signal hs X hw, mul_one]

/-- If K signals arrive, missing the threshold through count K on the
calendar clock is equivalent to missing it through K stream records. -/
theorem miss_iff {ω : Ω} {w : ℕ → α} (K : ℕ)
    (hread : ∀ i, ω ∈ signal i → R.read i ω = g (w (count signal i ω)))
    (hreach : ∃ n, K ≤ count signal n ω) :
    (∀ i, count signal i ω ≤ K →
      R.evidence (masked (constantStake F b hb) signal hs) X i ω < c) ↔
    ∀ k ≤ K, (readStream hg).evidence (constantStake (past α) b hb) X k w < c := by
  constructor
  · rintro h k hk
    obtain ⟨n, hn⟩ := hreach
    obtain ⟨i, _, hi⟩ := count_hit signal (hk.trans hn)
    rw [← hi, ← evidence_count R signal hs hg X hb hread]
    exact h i (hi.le.trans hk)
  · intro h i hi
    rw [evidence_count R signal hs hg X hb hread]
    exact h _ hi

private lemma miss_measurable (K : ℕ) :
    MeasurableSet {w | ∀ k ≤ K,
      (readStream hg).evidence (constantStake (past α) b hb) X k w < c} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun _ => measurableSet_lt ?_ measurable_const
  unfold Run.evidence capital
  apply Finset.measurable_prod
  intro i _
  exact (measurable_of_finite (fun z => 1 + b * X z)).comp ((readStream hg).measurable i)

/-- Exact equality for the law of the active stream, with arbitrary dependence.
The schedule need not be independent of that stream. -/
theorem miss_eq (u : Ω → ℕ → α) (hu : Measurable u) (K : ℕ)
    (hread : ∀ᵐ ω ∂μ, ∀ i, ω ∈ signal i → R.read i ω = g (u ω (count signal i ω)))
    (hreach : ∀ᵐ ω ∂μ, ∃ n, K ≤ count signal n ω) :
    μ.real {ω | ∀ i, count signal i ω ≤ K →
      R.evidence (masked (constantStake F b hb) signal hs) X i ω < c} =
    (μ.map u).real {w | ∀ k ≤ K,
      (readStream hg).evidence (constantStake (past α) b hb) X k w < c} := by
  rw [measureReal_def (μ.map u), Measure.map_apply hu (miss_measurable hg X hb K)]
  apply measureReal_congr
  filter_upwards [hread, hreach] with ω hω hK
  exact miss_iff R signal hs hg X hb K hω hK

include hg in
/-- A one-trial reciprocal bound transfers to a run with dependent
delays when the active stream itself has an independent product law. -/
theorem iid_power (ν : Measure α) [IsProbabilityMeasure ν]
    (hx : ∀ z, |X z| ≤ 1) (hb' : b ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) (hr : 0 ≤ r)
    (h : (∫ a, (1 + b * X (g a))⁻¹ ∂ν) ≤ r)
    (u : Ω → ℕ → α) (hu : Measurable u) (hmap : μ.map u = Measure.infinitePi (fun _ : ℕ => ν))
    (K : ℕ) (hread : ∀ᵐ ω ∂μ, ∀ i, ω ∈ signal i → R.read i ω = g (u ω (count signal i ω)))
    (hreach : ∀ᵐ ω ∂μ, ∃ n, K ≤ count signal n ω) :
    μ.real {ω | ∀ i, count signal i ω ≤ K →
      R.evidence (masked (constantStake F b ⟨hb'.1, hb'.2.le⟩) signal hs) X i ω < c} ≤
      c * r^K := by
  rw [miss_eq R signal hs hg X ⟨hb'.1, hb'.2.le⟩ u hu K hread hreach, hmap]
  exact stream_power ν hg hx hb' hc hr h K

end
end PhyslibBellTests.Herald
