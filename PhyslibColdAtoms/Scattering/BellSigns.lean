/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellConditioning

/-!
# A fixed-count sign test for Bell evidence

## Overview

Count the disagreements M and the positive changes K in all n records.
Reject the local model if M is positive and the signed total 2K − M is
at least 1.662√M for M ≥ 6400, or 2.5√M for smaller counts. The same
decision can be taken with integer arithmetic. Equal scores contribute
zero to both counts. They still use up trials, including double misses.

## Key results

* `BellLaw.signReject` is the rejection event on the original records.
* `BellLaw.signDecision_iff` verifies an integer implementation.
* `BellLaw.signReject_iff` connects it to the observed counts.

## Hypotheses

Prespecify n and the entire decision rule. No sampling law is needed
for the equivalence. Error bounds use independent, identically
distributed incident pairs and independent fair settings.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory Set
noncomputable section

/-- Threshold coefficient on the signed total for m disagreements. -/
def signCut (m : ℕ) : ℝ := if 6400 ≤ m then 1.662 else 2.5

/-- Rejection region in the two counts, ordered as (disagreements,
positive changes). Zero disagreements always lead to acceptance. -/
def signRegion : Set (ℕ × ℕ) :=
  {z | 0 < z.1 ∧ signCut z.1 * Real.sqrt z.1 ≤ 2 * (z.2 : ℝ) - z.1}

/-- Rejection event with a fixed number of incident pairs. -/
def signReject (n : ℕ) : Set (Fin n → Shot) :=
  {r | (activeCount r, plusCount r) ∈ signRegion}

/-- Exact decision on the two counts. Use unbounded integers for the
products. An explicit sign check precedes squaring. -/
def signDecision (m k : ℕ) : Bool :=
  decide (0 < m ∧ m < 2 * k ∧
    (if 6400 ≤ m then 831 else 1250) ^ 2 * m ≤ (500 * (2 * k - m)) ^ 2)

/-- The integer rule gives exactly the real threshold, including ties. -/
theorem signDecision_iff (m k : ℕ) : signDecision m k = true ↔ (m, k) ∈ signRegion := by
  simp only [signDecision, decide_eq_true_eq, signRegion, mem_ofPred_eq]
  refine and_congr_right fun hm => ?_
  let c : ℕ := if 6400 ≤ m then 831 else 1250
  have hc : 0 < (c : ℝ) := by unfold c; split <;> norm_num
  have ht : signCut m = (c : ℝ) / 500 := by unfold signCut c; split <;> norm_num
  have hs : 0 < Real.sqrt m := by positivity
  rw [ht]
  by_cases hk : m < 2 * k
  · rw [and_iff_right hk]
    have h : (m : ℝ) < 2 * k := by exact_mod_cast hk
    have hh := sq_le_sq₀ (mul_nonneg hc.le hs.le)
      (show 0 ≤ 500 * (2 * (k : ℝ) - m) by exact mul_nonneg (by norm_num) (sub_nonneg.mpr h.le))
    rw [mul_pow (c : ℝ), Real.sq_sqrt (Nat.cast_nonneg m)] at hh
    change c ^ 2 * m ≤ (500 * (2 * k - m)) ^ 2 ↔ _
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le]
    push_cast
    rw [hh]
    constructor <;> intro h' <;> linarith only [h']
  · have h : 2 * (k : ℝ) ≤ m := by exact_mod_cast le_of_not_gt hk
    exact iff_of_false (fun e => hk e.1)
      (not_le.mpr ((sub_nonpos.mpr h).trans_lt (by positivity)))

/-- Decision on the two observed totals for the original run. -/
theorem signReject_iff {n : ℕ} (r : Fin n → Shot) :
    r ∈ signReject n ↔ signDecision (activeCount r) (plusCount r) = true :=
  (signDecision_iff _ _).symm

end
end PhyslibColdAtoms.Scattering.BellLaw
