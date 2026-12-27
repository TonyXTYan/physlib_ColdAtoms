/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBinomial
import PhyslibColdAtoms.Scattering.BellRecord
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Conditioning on the number of disagreements

## Overview

With the conventional +1 score for a miss or a rejected input, a
disagreement changes the win indicator by exactly one in magnitude.
Write m for the number of disagreements among n incident pairs and
k for the number giving a positive change. The law of the two counts
is a binomial average over m followed by a binomial average over k.
The proof splits off one incident pair at a time and checks all three
values of the change. It retains the probability of m = 0, including
when the source never produces a disagreement.

## Key results

* `BellLaw.sum_change` and `BellLaw.count_bounds` recover the signed
  total and its support from the counts.
* `BellLaw.activity_eq_prob` and `BellLaw.signChance_eq_ratio` identify
  the two probabilities from the one-pair law.
* `BellLaw.activity_mul_sign` expresses the mean change in terms of
  the disagreement probability and the bias of its sign.
* `BellLaw.count_mean` gives the exact expectation of any statistic of
  the two counts.
* `BellLaw.count_event` gives the probability of any joint count event.
* `BellLaw.count_event_le` transfers a bound for each possible m to the
  whole fixed sample.

## Hypotheses

Use independent records with one law and independent uniform settings.
The number of incident pairs n is fixed in advance. The decomposition
applies to every admissible table under either hypothesis. It requires
no positive lower bound on the disagreement probability.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory Set
noncomputable section

/-- Number of disagreements, including both signs, among all incident pairs. -/
def activeCount {n : ℕ} (r : Fin n → Shot) : ℕ :=
  ∑ i, if change (r i) = 0 then 0 else 1

/-- Number of disagreements at the fourth setting pair, where the sign is positive. -/
def plusCount {n : ℕ} (r : Fin n → Shot) : ℕ :=
  ∑ i, if change (r i) = 1 then 1 else 0

variable (Q : BellLaw)

/-- Probability that the two scores disagree on one incident pair. -/
def activity : ℝ := ∫ s, change s ^ 2 ∂Q.shot

/-- Conditional probability of the positive sign among disagreements.
This is set to zero when a disagreement is impossible. -/
def signChance : ℝ := (Q.activity + (∫ s, change s ∂Q.shot)) / (2 * Q.activity)

/-- The disagreement probability is in the closed unit interval. -/
theorem activity_mem : Q.activity ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun s => sq_nonneg _), ?_⟩
  have h : ∀ s, change s ^ 2 ≤ 1 := by
    intro s
    rcases change_values s with h|h|h <;> norm_num [h]
  have hi := integral_mono (μ := Q.shot) (f := fun s => change s ^ 2)
    Integrable.of_finite (integrable_const (1 : ℝ)) h
  simpa [activity] using hi

/-- The mean change has magnitude at most the disagreement probability,
including when that probability is zero. -/
theorem change_abs_le_activity : |∫ s, change s ∂Q.shot| ≤ Q.activity := by
  refine le_trans (abs_integral_le_integral_abs) ?_
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro s
  rcases change_values s with h|h|h <;> norm_num [h]

/-- The probability of a positive sign is always in the closed unit interval. -/
theorem signChance_mem : Q.signChance ∈ Icc 0 1 := by
  have h := abs_le.mp Q.change_abs_le_activity
  rcases Q.activity_mem.1.eq_or_lt with h₀ | h₀
  · simp [signChance, ← h₀]
  · unfold signChance
    refine ⟨div_nonneg (by linarith only [h]) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]

/-- Multiplying the sign bias by the activity recovers the mean change. -/
theorem activity_mul_sign :
    Q.activity * (2 * Q.signChance - 1) = ∫ s, change s ∂Q.shot := by
  rcases Q.activity_mem.1.eq_or_lt with h₀ | h₀
  · have h := abs_le.mp Q.change_abs_le_activity
    rw [← h₀, zero_mul]
    linarith only [h, h₀]
  · unfold signChance
    field_simp
    ring

/-- A local law allows at most half of the disagreements to have positive sign. -/
theorem local_signChance_le (h : Q.IsLocal) : Q.signChance ≤ 1 / 2 := by
  rcases Q.activity_mem.1.eq_or_lt with h₀ | h₀
  · norm_num [signChance, ← h₀]
  · apply le_of_mul_le_mul_left _ h₀
    have he := Q.activity_mul_sign
    rw [change_mean] at he
    linarith only [he, Q.local_chsh_le h]

private lemma single_change (g : ℕ → ℕ → ℝ) (m k : ℕ) :
    (∫ s, g (m + if change s = 0 then 0 else 1)
      (k + if change s = 1 then 1 else 0) ∂Q.shot) =
    (1 - Q.activity) * g m k + Q.activity *
      ((1 - Q.signChance) * g (m + 1) k + Q.signChance * g (m + 1) (k + 1)) := by
  let a := (g (m + 1) k + g (m + 1) (k + 1)) / 2 - g m k
  let b := (g (m + 1) (k + 1) - g (m + 1) k) / 2
  have h (s : Shot) : g (m + if change s = 0 then 0 else 1)
      (k + if change s = 1 then 1 else 0) = g m k + a * change s ^ 2 + b * change s := by
    rcases change_values s with h|h|h <;> norm_num [h, a, b] <;> ring
  simp_rw [h]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, ← Q.activity_mul_sign]
  change g m k + a * Q.activity + b * _ = _
  unfold a b
  ring

private lemma trials_succ (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∫ r, g (activeCount r) (plusCount r) ∂Q.trials (n + 1)) =
      ∫ r, (1 - Q.activity) * g (activeCount r) (plusCount r) + Q.activity *
        ((1 - Q.signChance) * g (activeCount r + 1) (plusCount r) +
          Q.signChance * g (activeCount r + 1) (plusCount r + 1)) ∂Q.trials n := by
  have h : (∫ r, g (activeCount r) (plusCount r) ∂Q.trials (n + 1)) =
      ∫ x : Shot × (Fin n → Shot),
        g (activeCount x.2 + if change x.1 = 0 then 0 else 1)
          (plusCount x.2 + if change x.1 = 1 then 1 else 0) ∂Q.shot.prod (Q.trials n) := by
    unfold trials activeCount plusCount
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Q.shot) 0).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.cons_zero,
      cast_eq, Nat.add_comm]
  rw [h, integral_prod_symm _ Integrable.of_finite]
  simp_rw [Q.single_change]

/-- Every function of the counts has an exact expectation under the full
fixed sample, even at zero or unit disagreement probability. -/
theorem count_mean (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∫ r, g (activeCount r) (plusCount r) ∂Q.trials n) =
      binMean n Q.activity (fun m => binMean m Q.signChance (g m)) := by
  induction n generalizing g with
  | zero => simp [activeCount, plusCount, binMean_zero]
  | succ n ih =>
    let f (m k : ℕ) := (1 - Q.activity) * g m k + Q.activity *
      ((1 - Q.signChance) * g (m + 1) k + Q.signChance * g (m + 1) (k + 1))
    rw [Q.trials_succ]
    change (∫ r, f (activeCount r) (plusCount r) ∂Q.trials n) = _
    rw [ih f, binMean_succ n]
    simp only [f, binMean_linear, binMean_succ]

/-- The exact probability of a joint count event. The outer average
includes the probability of a sample without any disagreement. -/
theorem count_event (n : ℕ) (A : Set (ℕ × ℕ)) :
    (Q.trials n).real {r | (activeCount r, plusCount r) ∈ A} =
      binMean n Q.activity (fun m => binMean m Q.signChance (fun k => A.indicator 1 (m, k))) := by
  rw [← integral_indicator_one (Set.toFinite _).measurableSet,
    ← Q.count_mean n (fun m k => A.indicator 1 (m, k))]
  rfl

/-- A bound for each possible disagreement count gives a bound on the
unconditional event by averaging over all disagreement counts. -/
theorem count_event_le (n : ℕ) (A : Set (ℕ × ℕ)) {f : ℕ → ℝ}
    (h : ∀ m, m ≤ n → binMean m Q.signChance (fun k => A.indicator 1 (m, k)) ≤ f m) :
    (Q.trials n).real {r | (activeCount r, plusCount r) ∈ A} ≤ binMean n Q.activity f := by
  rw [Q.count_event]
  exact binMean_mono Q.activity_mem h

/-- A uniform bound for all disagreement counts needs no estimate of
the disagreement probability. -/
theorem count_event_le_const (n : ℕ) (A : Set (ℕ × ℕ)) {c : ℝ}
    (h : ∀ m, m ≤ n → binMean m Q.signChance (fun k => A.indicator 1 (m, k)) ≤ c) :
    (Q.trials n).real {r | (activeCount r, plusCount r) ∈ A} ≤ c := by
  exact (Q.count_event_le n A (f := fun _ => c) h).trans_eq (binMean_const n Q.activity c)

/-- The signed total computed from the records is twice the number of
positive changes minus the number of disagreements. -/
theorem sum_change {n : ℕ} (r : Fin n → Shot) :
    ∑ i, change (r i) = 2 * (plusCount r : ℝ) - activeCount r := by
  simp only [plusCount, activeCount, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases change_values (r i) with h|h|h <;> norm_num [h]

/-- The counts always lie in the support of the two binomial laws. -/
theorem count_bounds {n : ℕ} (r : Fin n → Shot) :
    plusCount r ≤ activeCount r ∧ activeCount r ≤ n := by
  refine ⟨Finset.sum_le_sum fun i _ => ?_, ?_⟩
  · rcases change_values (r i) with h|h|h <;> norm_num [h]
  · calc
      activeCount r ≤ ∑ _i : Fin n, (1 : ℕ) :=
        Finset.sum_le_sum fun _ _ => by split <;> norm_num
      _ = n := by simp


/-- Activity is exactly the probability of a nonzero change. -/
theorem activity_eq_prob : Q.activity = Q.shot.real {s | change s ≠ 0} := by
  rw [activity, ← integral_indicator_one (show MeasurableSet {s | change s ≠ 0} from trivial)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  rcases change_values s with h|h|h <;> norm_num [Set.indicator, h]

/-- The probability of a positive change factors into the probability
of a disagreement and its conditional probability of positive sign.
The identity still holds when disagreements are impossible. -/
theorem positive_change_prob :
    Q.shot.real {s | change s = 1} = Q.activity * Q.signChance := by
  have h (s : Shot) :
      ({s | change s = 1} : Set Shot).indicator (1 : Shot → ℝ) s =
        (1 / 2) * (change s ^ 2 + change s) := by
    rcases change_values s with h|h|h <;> norm_num [Set.indicator, h]
  rw [← integral_indicator_one (show MeasurableSet {s | change s = 1} from trivial)]
  simp_rw [h]
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    ← Q.activity_mul_sign]
  change 1 / 2 * (Q.activity + Q.activity * _) = _
  ring

/-- The sign probability is the ordinary conditional frequency ratio,
using Lean's zero value for division by zero. -/
theorem signChance_eq_ratio :
    Q.signChance = Q.shot.real {s | change s = 1} / Q.shot.real {s | change s ≠ 0} := by
  rw [Q.positive_change_prob, ← Q.activity_eq_prob]
  by_cases h : Q.activity = 0
  · simp [signChance, h]
  · field_simp

end
end PhyslibColdAtoms.Scattering.BellLaw
