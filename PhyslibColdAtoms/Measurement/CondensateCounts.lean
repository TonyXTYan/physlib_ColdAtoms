/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Sum
import PhyslibQuantumMechanics.Nonlocality.Circuit

/-!
# Counting the two spin ports of a condensate

## Overview

The count k in the negative spin port leaves N − k in the positive
port. Every count from 0 to N contributes to one of two parities.
For either fully polarised input and an equatorial analyser, the
binomial weight of each parity is one half for every N > 0.

## Key results

* `sum_weight_pow` evaluates the two-port generating function.
* `sum_sign_weight` gives the alternating sum and `sum_parity_weight`
  separates the even and odd counts.

The vacuum has even parity with certainty and needs separate treatment.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Finset

noncomputable section

/-- Even counts give false (+1) and odd counts give true (−1). -/
def parity (k : ℕ) : Bool := decide (Odd k)

theorem parity_even (k : ℕ) : parity k = false ↔ Even k := by
  simp [parity]

theorem parity_odd (k : ℕ) : parity k = true ↔ Odd k := by
  simp [parity]

/-- The product of the N single-atom signs is fixed by the count. -/
theorem sign_parity (k : ℕ) : Circuit.sign (parity k) = (-1 : ℝ) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [(parity_even k).mpr h, h.neg_one_pow]
    rfl
  · rw [(parity_odd k).mpr h, h.neg_one_pow]
    rfl

/-- Binomial weight of a count at a balanced splitter. -/
def weight (N k : ℕ) : ℝ := N.choose k / (2 : ℝ) ^ N

theorem weight_nonneg (N k : ℕ) : 0 ≤ weight N k := by
  unfold weight
  positivity

/-- Weight every negative-port atom by s and every positive-port atom by t. -/
theorem sum_weight_pow (N : ℕ) (s t : ℝ) :
    (∑ k ∈ range (N + 1), weight N k * (s ^ k * t ^ (N - k))) = ((s + t) / 2) ^ N := by
  rw [div_pow, add_pow, Finset.sum_div]
  exact sum_congr rfl fun k _ => by unfold weight; ring

theorem sum_weight (N : ℕ) : (∑ k ∈ range (N + 1), weight N k) = 1 := by
  simpa using sum_weight_pow N 1 1

theorem sum_sign_weight {N : ℕ} (hN : 0 < N) :
    (∑ k ∈ range (N + 1), Circuit.sign (parity k) * weight N k) = 0 := by
  simpa [sign_parity, mul_comm, zero_pow hN.ne'] using sum_weight_pow N (-1) 1

/-- Half the weight is in each parity class even for odd total population. -/
theorem sum_parity_weight {N : ℕ} (hN : 0 < N) (a : Bool) :
    (∑ k ∈ range (N + 1), if parity k = a then weight N k else 0) = 1 / 2 := by
  have h (k : ℕ) : (if parity k = a then weight N k else 0) =
      (weight N k + Circuit.sign a * (Circuit.sign (parity k) * weight N k)) / 2 := by
    cases parity k <;> cases a <;> norm_num [Circuit.sign]
  simp_rw [h]
  rw [← Finset.sum_div, sum_add_distrib, ← Finset.mul_sum, sum_sign_weight hN, sum_weight]
  ring

end
end PhyslibColdAtoms.CondensateBell
