/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBinomial

/-!
# Equal-cost benchmark for decisions based on two counts

## Overview

Compare two abstract count laws. Under both, the number M of
disagreements is binomial with n trials and probability p. Conditional
on M, the number K of positive signs has probability 1/2 under the
null and (1 + d)/2 under the alternative. A decision specifies a
rejection probability for every attainable pair (M, K).

At each pair the smaller of the two masses is the least contribution
to the sum of the false-alarm and miss probabilities. Rejecting when
the likelihood ratio is at least one attains that sum. Either action
on a tie costs the same, including a sample with no disagreements.
An extra draw cannot raise the minimum sum.

## Key results

* `BellLaw.countRisk_likelihoodCut` gives the exact sum for the
  likelihood-ratio decision.
* `BellLaw.minimumCountRisk_le` bounds every randomised count decision.
* `BellLaw.minimumCountRisk_antitone` compares fixed run lengths.
* `BellLaw.minimumCountRisk_excludes` turns a strict lower bound on the
  sum into an obstruction to simultaneous error control.

## Hypotheses

Use fixed sample sizes, common disagreement probability p in [0, 1]
and alternative sign bias d in [0, 1]. Several identities hold
algebraically for arbitrary real parameters. The comparison concerns
only decisions based on (M, K) for this pair of abstract distributions.
It gives no claim of physical realisability or optimality for other
data. Minimising the sum need not balance the two errors.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Set
noncomputable section

/-- Likelihood ratio of the two count laws on their common null support.
This expression also covers d = 1, with the usual convention 0⁰ = 1. -/
def countLikelihood (d : ℝ) (m k : ℕ) : ℝ := (1 + d) ^ k * (1 - d) ^ (m - k)

/-- Reject when the alternative mass is at least the null mass. -/
def likelihoodCut (d : ℝ) (m k : ℕ) : ℝ := if 1 ≤ countLikelihood d m k then 1 else 0

/-- Sum of the false-alarm and miss probabilities when g m k is the
chance of rejecting at the observed counts. -/
def countRisk (n : ℕ) (p d : ℝ) (g : ℕ → ℕ → ℝ) : ℝ :=
  binMean n p (fun m => binMean m (1 / 2) (g m)) +
    binMean n p (fun m => binMean m ((1 + d) / 2) (fun k => 1 - g m k))

/-- Sum of the smaller masses at every possible count pair. -/
def minimumCountRisk (n : ℕ) (p d : ℝ) : ℝ :=
  binMean n p (fun m => binMean m (1 / 2) (fun k => min 1 (countLikelihood d m k)))

/-- The likelihood rule is an admissible deterministic decision at every pair. -/
theorem likelihoodCut_mem (d : ℝ) (m k : ℕ) : likelihoodCut d m k ∈ Icc 0 1 := by
  unfold likelihoodCut
  split <;> norm_num

/-- Multiplication by the sign likelihood ratio gives the alternative
mass. The common probability of M is unchanged. -/
theorem countLikelihood_mass (d : ℝ) (m k : ℕ) :
    binMass m ((1 + d) / 2) k = binMass m (1 / 2) k * countLikelihood d m k := by
  rw [binMass, binMass, countLikelihood,
    show 1 - (1 + d) / 2 = (1 - 1 / 2) * (1 - d) by ring,
    show (1 + d) / 2 = 1 / 2 * (1 + d) by ring, mul_pow, mul_pow]
  ring

private lemma countRisk_eq (n : ℕ) (p d : ℝ) (g : ℕ → ℕ → ℝ) :
    countRisk n p d g = binMean n p (fun m => binMean m (1 / 2)
      (fun k => g m k + countLikelihood d m k * (1 - g m k))) := by
  rw [countRisk, ← binMean_add]
  apply congrArg (binMean n p)
  funext m
  rw [binMean_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [countLikelihood_mass, mul_assoc]

/-- The likelihood cut attains the sum of the pointwise smaller masses. -/
theorem countRisk_likelihoodCut (n : ℕ) (p d : ℝ) :
    countRisk n p d (likelihoodCut d) = minimumCountRisk n p d := by
  rw [countRisk_eq, minimumCountRisk]
  apply congrArg (binMean n p)
  funext m
  apply congrArg (binMean m (1 / 2))
  funext k
  by_cases h : 1 ≤ countLikelihood d m k
  · simp [likelihoodCut, h]
  · simp [likelihoodCut, h, min_eq_right (le_of_not_ge h)]

/-- Any decision using only the counts, including a randomised one,
has error sum at least that of the likelihood cut. -/
theorem minimumCountRisk_le {n : ℕ} {p d : ℝ} {g : ℕ → ℕ → ℝ} (hp : p ∈ Icc 0 1)
    (hg : ∀ m, m ≤ n → ∀ k, k ≤ m → g m k ∈ Icc 0 1) :
    minimumCountRisk n p d ≤ countRisk n p d g := by
  rw [minimumCountRisk, countRisk_eq]
  refine binMean_mono hp fun m hm => binMean_mono (by norm_num [mem_Icc]) fun k hk => ?_
  have h := hg m hm k hk
  rcases le_total 1 (countLikelihood d m k) with hl | hl
  · rw [min_eq_left hl]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.2)]
  · rw [min_eq_right hl]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) h.1]

-- Given one more disagreement, the two new likelihood ratios average
-- to the old one under fair signs. Capping at one can only lower the mean.
private lemma minimum_sign_antitone (d : ℝ) :
    Antitone fun m => binMean m (1 / 2) (fun k => min 1 (countLikelihood d m k)) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [binMean_succ, ← binMean_linear]
  refine binMean_mono (by norm_num [mem_Icc]) fun k hk => ?_
  have hl : countLikelihood d (m + 1) k = countLikelihood d m k * (1 - d) := by
    rw [countLikelihood, countLikelihood, show m + 1 - k = m - k + 1 by omega, pow_succ]
    ring
  have hr : countLikelihood d (m + 1) (k + 1) = countLikelihood d m k * (1 + d) := by
    rw [countLikelihood, countLikelihood, Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  rw [hl, hr]
  refine le_min ?_ ?_
  · linarith only [min_le_left 1 (countLikelihood d m k * (1 - d)),
      min_le_left 1 (countLikelihood d m k * (1 + d))]
  · linarith only [min_le_right 1 (countLikelihood d m k * (1 - d)),
      min_le_right 1 (countLikelihood d m k * (1 + d))]

/-- With p and d fixed, the minimum possible sum of the two errors
is nonincreasing in the number of incident pairs. -/
theorem minimumCountRisk_antitone {p : ℝ} (hp : p ∈ Icc 0 1) (d : ℝ) :
    Antitone fun n => minimumCountRisk n p d := by
  apply antitone_nat_of_succ_le
  intro n
  unfold minimumCountRisk
  rw [binMean_succ]
  let f (m : ℕ) := binMean m (1 / 2) (fun k => min 1 (countLikelihood d m k))
  have h : binMean n p (fun m => f (m + 1)) ≤ binMean n p f :=
    binMean_mono hp fun m _ => minimum_sign_antitone d (Nat.le_succ m)
  change (1 - p) * binMean n p f + p * binMean n p (fun m => f (m + 1)) ≤ binMean n p f
  linarith only [mul_le_mul_of_nonneg_left h hp.1]

/-- If the minimum error sum at N exceeds twice the target, then for
any n ≤ N at least one error strictly exceeds the target. -/
theorem minimumCountRisk_excludes {n N : ℕ} {p d α : ℝ} {g : ℕ → ℕ → ℝ}
    (hp : p ∈ Icc 0 1) (hn : n ≤ N) (hb : 2 * α < minimumCountRisk N p d)
    (hg : ∀ m, m ≤ n → ∀ k, k ≤ m → g m k ∈ Icc 0 1) :
    α < binMean n p (fun m => binMean m (1 / 2) (g m)) ∨
      α < binMean n p (fun m => binMean m ((1 + d) / 2) (fun k => 1 - g m k)) := by
  have h := hb.trans_le ((minimumCountRisk_antitone hp d hn).trans (minimumCountRisk_le hp hg))
  unfold countRisk at h
  by_contra! he
  linarith only [h, he.1, he.2]

end
end PhyslibColdAtoms.Scattering.BellLaw
