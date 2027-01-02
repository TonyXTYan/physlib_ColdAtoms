/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Distributions.Binomial

/-!
# Binomial averages for signed Bell records

## Overview

Records with opposite scores contribute one of two signs to the Bell
statistic. The number of such records has a binomial law. Given that
number, the number of positive changes also has a binomial law. These
finite averages use natural indices and real weights so the same
formula applies at zero counts and at both endpoint probabilities.

## Key results

* `BellLaw.binMean_eq_integral` identifies the average with the
  integral against the binomial measure in Mathlib.
* `BellLaw.binMass_sum` normalises the weights.
* `BellLaw.binMean_succ` adds one independent draw to an average.
* `BellLaw.binMean_pow` evaluates the probability generating function.
* `BellLaw.binMean_reflect` exchanges the two signs.
* `BellLaw.binMean_mono_param` compares upper tails at different
  probabilities of a positive sign.

## Hypotheses

The order comparisons assume probabilities in [0,1]. Normalisation
and the recurrence are polynomial identities over the reals. The
binomial law describes a fixed number of independent draws with a
common probability of success.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open Finset MeasureTheory
noncomputable section

/-- Probability of exactly k successes in n independent draws. -/
def binMass (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)

/-- Average a function of the number of successes, including zero. -/
def binMean (n : ℕ) (q : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), binMass n q k * g k

/-- On the probability interval these weights agree with the
singletons of the binomial measure in Mathlib. -/
theorem binMass_eq_singleton (n k : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    binMass n q k = (ProbabilityTheory.binomial n ⟨q, hq⟩).real {k} :=
  (ProbabilityTheory.binomial_real_singleton n k ⟨q, hq⟩).symm

/-- The finite sum computes the binomial integral, including at the
two degenerate probabilities. -/
theorem binMean_eq_integral (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1) (g : ℕ → ℝ) :
    binMean n q g = ∫ k, g k ∂ProbabilityTheory.binomial n ⟨q, hq⟩ := by
  have hr : Iic n = range (n + 1) := by ext; simp
  rw [ProbabilityTheory.integral_binomial, hr]
  rfl

/-- Each weight is nonnegative for every probability, including both endpoints. -/
theorem binMass_nonneg {q : ℝ} (hq : q ∈ Set.Icc 0 1) (n k : ℕ) :
    0 ≤ binMass n q k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 k))
    (pow_nonneg (sub_nonneg.mpr hq.2) _)

/-- The binomial expansion gives total probability one. -/
theorem binMass_sum (n : ℕ) (q : ℝ) : (∑ k ∈ range (n + 1), binMass n q k) = 1 := by
  have h := add_pow q (1 - q) n
  rw [add_sub_cancel, one_pow] at h
  refine (sum_congr rfl fun k _ => ?_).trans h.symm
  unfold binMass
  ring

/-- The mean of a constant is that constant. -/
theorem binMean_const (n : ℕ) (q c : ℝ) : binMean n q (fun _ => c) = c := by
  rw [binMean, ← sum_mul, binMass_sum, one_mul]

/-- In the absence of draws the number of successes is zero. -/
theorem binMean_zero (q : ℝ) (g : ℕ → ℝ) : binMean 0 q g = g 0 := by
  simp [binMean, binMass]

/-- Compare two averages by comparing only the attainable counts. -/
theorem binMean_mono {n : ℕ} {q : ℝ} {g f : ℕ → ℝ} (hq : q ∈ Set.Icc 0 1)
    (h : ∀ k, k ≤ n → g k ≤ f k) : binMean n q g ≤ binMean n q f := by
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h k ?_) (binMass_nonneg hq n k)
  exact Nat.lt_succ_iff.mp (mem_range.mp hk)

/-- Pull a constant factor out of a binomial average. -/
theorem binMean_mul (n : ℕ) (p c : ℝ) (g : ℕ → ℝ) :
    binMean n p (fun k => c * g k) = c * binMean n p g := by
  simp only [binMean, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The mean of a sum is the sum of the means. -/
theorem binMean_add (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    binMean n p (fun k => f k + g k) = binMean n p f + binMean n p g := by
  simp only [binMean, mul_add, sum_add_distrib]

/-- Linearity in the statistic for any two coefficients. -/
theorem binMean_linear (n : ℕ) (q a b : ℝ) (g f : ℕ → ℝ) :
    binMean n q (fun k => a * g k + b * f k) = a * binMean n q g + b * binMean n q f := by
  rw [binMean_add, binMean_mul, binMean_mul]

/-- The probability generating function, valid also when t is zero. -/
theorem binMean_pow (n : ℕ) (p t : ℝ) :
    binMean n p (fun k => t ^ k) = (1 - p + p * t) ^ n := by
  rw [add_comm (1 - p), add_pow, binMean]
  exact sum_congr rfl fun _ _ => by rw [binMass, mul_pow]; ring

/-- Complement an indicator under the same probability. -/
theorem binMean_compl (n : ℕ) (q : ℝ) (g : ℕ → ℝ) :
    binMean n q (fun k => 1 - g k) = 1 - binMean n q g := by
  simp only [binMean, mul_sub, mul_one, sum_sub_distrib, binMass_sum]

/-- Exchanging successes and failures also complements the probability. -/
theorem binMass_reflect (n : ℕ) (q : ℝ) {k : ℕ} (hk : k ≤ n) :
    binMass n (1 - q) k = binMass n q (n - k) := by
  rw [binMass, binMass, Nat.choose_symm hk, Nat.sub_sub_self hk, sub_sub_cancel]
  ring

/-- The number of failures has the binomial law with complementary parameter. -/
theorem binMean_reflect (n : ℕ) (q : ℝ) (g : ℕ → ℝ) :
    binMean n (1 - q) g = binMean n q (fun k => g (n - k)) := by
  rw [binMean, binMean, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have h := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.add_sub_cancel, binMass_reflect n q (Nat.sub_le _ _), Nat.sub_sub_self h]

/-- Separate off one draw, leaving n independent draws in each branch. -/
theorem binMean_succ (n : ℕ) (q : ℝ) (g : ℕ → ℝ) :
    binMean (n + 1) q g = (1 - q) * binMean n q g + q * binMean n q (fun k => g (k + 1)) := by
  have step (k : ℕ) (hk : k ∈ range n) :
      binMass (n + 1) q (k + 1) * g (k + 1) =
      (1 - q) * (binMass n q (k + 1) * g (k + 1)) + q * (binMass n q k * g (k + 1)) := by
    rw [mem_range] at hk
    have hnk : n - k = n - (k + 1) + 1 := by omega
    simp only [binMass, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
      hnk, pow_succ]
    ring
  rw [binMean, binMean, binMean, sum_range_succ _ (n + 1), sum_range_succ' _ n,
    sum_congr rfl step, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [sum_range_succ' (fun k => binMass n q k * g k),
    sum_range_succ (fun k => binMass n q k * g (k + 1))]
  simp only [binMass, Nat.choose_self, Nat.choose_zero_right, Nat.sub_self,
    Nat.sub_zero, Nat.cast_one, pow_zero, one_mul, mul_one, pow_succ]
  ring

/-- Increasing the probability of success raises the mean of any
increasing statistic. In particular this controls every upper tail. -/
theorem binMean_mono_param (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hpq : p ≤ q) {g : ℕ → ℝ} (hg : Monotone g) : binMean n p g ≤ binMean n q g := by
  induction n generalizing g with
  | zero => rw [binMean_zero, binMean_zero]
  | succ n ih =>
    rw [binMean_succ, binMean_succ]
    have hs : Monotone (fun k => g (k + 1)) := fun _ _ hk => hg (Nat.succ_le_succ hk)
    have hh : binMean n q g ≤ binMean n q (fun k => g (k + 1)) :=
      binMean_mono hq fun k _ => hg (Nat.le_succ k)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hg) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (ih hs) hp.1)).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hh)]

/-- A decreasing statistic, such as the indicator of a lower tail,
has a decreasing expectation in the binomial parameter. -/
theorem binMean_anti_param (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hpq : p ≤ q) {g : ℕ → ℝ} (hg : Antitone g) : binMean n q g ≤ binMean n p g := by
  have hm : Monotone (fun k => 1 - g k) := fun _ _ h => sub_le_sub_left (hg h) _
  have h := binMean_mono_param n hp hq hpq hm
  rw [binMean_compl, binMean_compl] at h
  linarith only [h]

end
end PhyslibColdAtoms.Scattering.BellLaw
