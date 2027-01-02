/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBinomial
import PhyslibColdAtoms.Scattering.BellWinRate
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Concentration for the number of changes and for small sign samples

## Overview

A fixed run produces a random number of changes in the Bell score.
An exponential bound controls the chance of too few changes. When the
observed count is small, Hoeffding's inequality also controls the
conditional sign test. Both estimates apply directly to finite binomial
averages, including laws with probability zero or one.

## Key results

* `BellLaw.binMean_few` spends at most one part in a thousand on the
  lower tail of the change count.
* `BellLaw.binMean_low` controls a fixed relative shortfall at larger means.
* `BellLaw.binMean_small` bounds the upper tail at 2.5 times the fair
  sign standard deviation by 0.049.

## Hypotheses

The lower tails use a positive mean count, at least 12000 for the
relative bound. The upper tail uses a positive number of draws.
All assume a common probability in [0,1].
No asymptotic approximation enters either estimate.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory Set ProbabilityTheory
noncomputable section

private theorem exponential_mean {n : ℕ} {q c t b : ℝ} {g : ℕ → ℝ}
    (hq : q ∈ Icc 0 1) (hb : 1 - q + q * Real.exp t ≤ Real.exp b)
    (hg : ∀ k ≤ n, g k ≤ Real.exp (c + t * k)) :
    binMean n q g ≤ Real.exp (c + n * b) := by
  have hbase : 0 ≤ 1 - q + q * Real.exp t :=
    add_nonneg (sub_nonneg.mpr hq.2) (mul_nonneg hq.1 (Real.exp_pos _).le)
  calc
    _ ≤ binMean n q (fun k => Real.exp c * Real.exp t ^ k) := by
      refine binMean_mono hq fun k hk => (hg k hk).trans_eq ?_
      rw [Real.exp_add, mul_comm t, Real.exp_nat_mul]
    _ ≤ _ := by
      rw [binMean_mul, binMean_pow, Real.exp_add, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hb n) (Real.exp_pos _).le

private theorem bernoulli_mgf {q : ℝ} (hq : q ∈ Icc 0 1) (t : ℝ) :
    1 - q + q * Real.exp t ≤ Real.exp (q * t + t ^ 2 / 8) := by
  let p : unitInterval := ⟨q, hq⟩
  let μ := bernoulliMeasure true false p
  let X : Bool → ℝ := fun i => if i then 1 else 0
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (measurable_of_finite _).aemeasurable (ae_of_all _ fun i => by cases i <;> norm_num [X])).mgf_le t
  have he : ∫ i, X i ∂μ = q := by simp [μ, integral_bernoulliMeasure, p, X]
  have hm : mgf X μ t = 1 - q + q * Real.exp t := by
    simp [mgf, μ, integral_bernoulliMeasure, p, X, add_comm]
  rw [he] at h
  simp only [sub_eq_add_neg, mgf_add_const] at h
  rw [hm, mul_neg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    ← Real.exp_add] at h
  refine h.trans_eq ?_
  norm_num
  ring_nf

private theorem bernoulli_drop {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h0 : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith [sq_nonneg (t - 1)]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    (1 : ℝ) ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by
      nlinarith [sq_nonneg (t ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg ht) h0

private lemma exp_small : Real.exp (-3.125) ≤ 0.049 := by
  rw [show (-3.125 : ℝ) = -3 + -0.125 by norm_num, Real.exp_add, Real.exp_neg (0.125),
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [exp_neg_three, Real.add_one_le_exp 0.125]

private lemma exp_few : Real.exp (-7.03125) ≤ 0.001 := by
  have he : 1000 ≤ Real.exp 7 := by
    rw [show (7 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (1000 : ℝ) ≤ 2.7182818283 ^ 7)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
  refine le_trans (Real.exp_le_exp.mpr (by norm_num : (-7.03125 : ℝ) ≤ -7)) ?_
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [he]

/-- A bound for a binomial upper tail, useful even below the range of
the sharper estimate based on individual masses. -/
theorem binMean_small {m : ℕ} {q : ℝ} (hm : 0 < m) (hq : q ∈ Icc 0 1)
    {g : ℕ → ℝ} (h : ∀ k ≤ m, g k ≤
      if 2.5 * Real.sqrt m ≤ 2 * ((k : ℝ) - m * q) then 1 else 0) :
    binMean m q g ≤ 0.049 := by
  let t := 5 / Real.sqrt m
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * Real.sqrt m = 5 := div_mul_cancel₀ _ (by positivity)
  have hh : (m : ℝ) * t ^ 2 = 25 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg m), ← mul_pow, mul_comm, ht']
    norm_num
  refine (exponential_mean (c := -t * (m * q + 1.25 * Real.sqrt m))
    hq (bernoulli_mgf hq t) ?_).trans ?_
  · intro k hk
    refine (h k hk).trans ?_
    split
    · next h =>
        rw [Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h ht.le]
    · exact (Real.exp_pos _).le
  · exact le_trans (Real.exp_le_exp.mpr (by linarith only [hh, ht'])) exp_small

/-- A run of n incident pairs has fewer than np − 3.75√(np) changes
with probability at most 0.001 when the change probability is p. -/
theorem binMean_few (n : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) (hx : 0 < n * p) :
    binMean n p (fun m => if (m : ℝ) < n * p - 3.75 * Real.sqrt (n * p)
      then 1 else 0) ≤ 0.001 := by
  let t := 3.75 / Real.sqrt (n * p)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * Real.sqrt (n * p) = 3.75 := div_mul_cancel₀ _ (by positivity)
  have hh : n * p * t ^ 2 = (3.75 : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt hx.le, ← mul_pow, mul_comm, ht']
  have hb : 1 - p + p * Real.exp (-t) ≤ Real.exp (p * (-t + t ^ 2 / 2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left (bernoulli_drop ht.le) hp.1]
  refine (exponential_mean (c := t * (n * p - 3.75 * Real.sqrt (n * p))) hp hb ?_).trans ?_
  · intro k _
    split
    · next h =>
        rw [Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h.le ht.le]
    · exact (Real.exp_pos _).le
  · exact le_trans (Real.exp_le_exp.mpr (by linarith only [hh, ht'])) exp_few


/-- With at least 12000 expected changes, a shortfall of more than
5% has probability at most one part in ten thousand. -/
theorem binMean_low (n : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) (hx : 12000 ≤ n * p) :
    binMean n p (fun m => if (m : ℝ) < 0.95 * (n * p) then 1 else 0) ≤ 0.0001 := by
  have hb : 1 - p + p * Real.exp (-0.05) ≤ Real.exp (-0.04875 * p) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left (bernoulli_drop (by norm_num : (0 : ℝ) ≤ 0.05)) hp.1]
  refine (exponential_mean (c := 0.05 * (0.95 * (n * p))) hp hb ?_).trans ?_
  · intro k _
    split
    · next h => exact Real.one_le_exp_iff.mpr (by linarith only [h])
    · exact (Real.exp_pos _).le
  · have he : 10000 ≤ Real.exp 15 := by
      rw [show (15 : ℝ) = (15 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact le_trans (by norm_num : (10000 : ℝ) ≤ 2 ^ 15)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _)
    refine le_trans (b := Real.exp (-15)) (Real.exp_le_exp.mpr (by linarith only [hx])) ?_
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [he]


end
end PhyslibColdAtoms.Scattering.BellLaw
