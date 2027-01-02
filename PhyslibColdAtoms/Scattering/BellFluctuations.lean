/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellBinomial

/-!
# Averaging a conditional error over the disagreement count

## Overview

The number of disagreements M in n independent trials has mean x = np.
A linear term in M − x has zero mean. For the relative deviation, the
mean of the quadratic term is (1 − p)/x. This controls a conditional
error estimate which varies with the count. The low-count tail is
charged separately.

## Key results

* `BellLaw.binMean_centered` and `BellLaw.binMean_variance` give the
  exact first and second central moments.
* `BellLaw.binMean_fluctuation_bound` combines the moments and a supplied
  tail bound to show that the unconditional error is at most 5%.

## Hypotheses

For the error bound, the mean is at least 12000. The given quadratic
estimate must hold at every attainable count, including the extra
allowance of one below 95% of the mean. The probability of that lower
tail must be at most 0.0001. The moment identities require no such
restrictions.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

noncomputable section

-- Record the two possible increments of the centred count.
private lemma binMean_step (n : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    binMean (n + 1) p (fun m => f ((m : ℝ) - (n + 1 : ℕ) * p)) =
      (1 - p) * binMean n p (fun m => f ((m : ℝ) - n * p + (-p))) +
        p * binMean n p (fun m => f ((m : ℝ) - n * p + (1 - p))) := by
  have h₁ (m : ℕ) : ((m + 1 : ℕ) : ℝ) - (n + 1 : ℕ) * p =
      (m : ℝ) - n * p + (1 - p) := by push_cast; ring
  have h₀ (m : ℕ) : (m : ℝ) - (n + 1 : ℕ) * p =
      (m : ℝ) - n * p + (-p) := by push_cast; ring
  rw [binMean_succ]
  simp_rw [h₁, h₀]

/-- The deviation of the count from its mean has expectation zero. -/
theorem binMean_centered (n : ℕ) (p : ℝ) :
    binMean n p (fun m => (m : ℝ) - n * p) = 0 := by
  induction n with
  | zero => simp [binMean_zero]
  | succ n ih =>
    rw [binMean_step n p (fun y => y)]
    simp only [binMean_add, binMean_const, ih]
    ring

private lemma binMean_shift_square (n : ℕ) (p c : ℝ) :
    binMean n p (fun m => ((m : ℝ) - n * p + c) ^ 2) =
      binMean n p (fun m => ((m : ℝ) - n * p) ^ 2) + c ^ 2 := by
  have h (y : ℝ) : (y + c) ^ 2 = y ^ 2 + 2 * c * y + c ^ 2 := by ring
  simp_rw [h]
  rw [binMean_add, binMean_add, binMean_mul, binMean_centered, binMean_const]
  ring

/-- The variance of the count is np(1 − p), including the deterministic endpoints. -/
theorem binMean_variance (n : ℕ) (p : ℝ) :
    binMean n p (fun m => ((m : ℝ) - n * p) ^ 2) = n * p * (1 - p) := by
  induction n with
  | zero => simp [binMean_zero]
  | succ n ih =>
    rw [binMean_step n p (fun y => y ^ 2)]
    simp only [binMean_shift_square, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Average a quadratic upper bound on the conditional error. The
linear term cancels, and the separate lower tail adds at most 0.0001. -/
theorem binMean_fluctuation_bound {n : ℕ} {p x : ℝ} {g : ℕ → ℝ}
    (hp : p ∈ Set.Icc 0 1) (he : x = n * p) (hx : 12000 ≤ x)
    (hg : ∀ m, m ≤ n → g m ≤ 0.0498 - 0.17 * (((m : ℝ) - x) / x) +
      (((m : ℝ) - x) / x) ^ 2 + (if (m : ℝ) < 0.95 * x then 1 else 0))
    (ht : binMean n p (fun m => if (m : ℝ) < 0.95 * x then 1 else 0) ≤ 0.0001) :
    binMean n p g ≤ 0.05 := by
  have hc : binMean n p (fun m => (m : ℝ) - x) = 0 := by rw [he, binMean_centered]
  have hv : binMean n p (fun m => ((m : ℝ) - x) ^ 2) = x * (1 - p) := by
    rw [he, binMean_variance]
  have hv' : 1 / x ^ 2 * (x * (1 - p)) ≤ 1 / 12000 := by
    have hx0 : 0 < x := by linarith only [hx]
    field_simp
    linarith only [hx, hp.1]
  calc
    binMean n p g ≤ binMean n p (fun m =>
        0.0498 + (-0.17 / x) * ((m : ℝ) - x) + 1 / x ^ 2 * ((m : ℝ) - x) ^ 2 +
          (if (m : ℝ) < 0.95 * x then 1 else 0)) := by
      refine binMean_mono hp fun m hm => (hg m hm).trans_eq ?_
      ring
    _ ≤ 0.05 := by
      rw [binMean_add, binMean_add, binMean_add, binMean_const, binMean_mul,
        binMean_mul, hc, hv, mul_zero, add_zero]
      linarith only [hv', ht]

end
end PhyslibColdAtoms.Scattering.BellLaw
