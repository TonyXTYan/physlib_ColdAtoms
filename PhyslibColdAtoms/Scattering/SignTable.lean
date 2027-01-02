/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellSigns

/-!
# Computing the sign test from aggregated records

## Overview

Keep one integer tally for each of the four setting pairs and nine
outcomes. On either arm only port 1 is negative. The other port and a
miss are positive. A disagreement adds to M and, at the fourth setting,
also to K. The calculation uses only the 36 tallies and the prespecified
incident count. It returns no decision if the totals disagree.

## Key results

* `BellLaw.tableDecision` checks the total and makes the decision using
  integer arithmetic.
* `BellLaw.tableDecision_records` proves agreement with the sign test
  on the original sequence, for every possible sequence.
* `BellLaw.tableReject_eq` gives equality of the two rejection events.

## Hypotheses

Group the records by both settings and both outcomes without dropping
any trials. Rejections and missed detections have the same positive
score. Equivalence is deterministic. Error guarantees still require the
fixed-count sampling hypotheses of the sign test.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open PhyslibQuantumMechanics.Bell
noncomputable section

/-- Exactly one detector reports the negative port. -/
def disagrees (s : Shot) : Bool := (s.2.2.1 == some 1) != (s.2.2.2 == some 1)

/-- A disagreement on the fourth setting pair gives a positive change. -/
def gains (s : Shot) : Bool := s.1 && s.2.1 && disagrees s

/-- Add the integer tallies in the bins selected by a predicate. -/
def tally (H : Shot → ℕ) (b : Shot → Bool) : ℕ := ∑ s, if b s then H s else 0

/-- Given the prespecified number of trials, return the decision or
`none` for a mismatch in the total. True means reject the local null. -/
def tableDecision (n : ℕ) (H : Shot → ℕ) : Option Bool :=
  if (∑ s, H s) = n then some (signDecision (tally H disagrees) (tally H gains)) else none

/-- Histogram of the full setting and outcome records. -/
def histogram {n : ℕ} (r : Fin n → Shot) (s : Shot) : ℕ := by
  classical
  exact ∑ i, if r i = s then 1 else 0

/-- Grouping every record once preserves the incident count. -/
theorem histogram_total {n : ℕ} (r : Fin n → Shot) : ∑ s, histogram r s = n := by
  classical
  unfold histogram
  rw [Finset.sum_comm]
  simp

private lemma tally_histogram {n : ℕ} (r : Fin n → Shot) (b : Shot → Bool) :
    tally (histogram r) b = ∑ i, if b (r i) then 1 else 0 := by
  classical
  unfold tally histogram
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (r i)]
  · simp
  · intro s _ h
    simp [Ne.symm h]
  · simp

private theorem flags (s : Shot) :
    (if disagrees s then (1 : ℕ) else 0) = (if change s = 0 then 0 else 1) ∧
    (if gains s then (1 : ℕ) else 0) = (if change s = 1 then 1 else 0) := by
  rcases s with ⟨a, b, i, j⟩
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [gains, disagrees, change, win, value, target]

/-- The selected tallies are exactly the two counts in the conditional law. -/
theorem tally_counts {n : ℕ} (r : Fin n → Shot) :
    tally (histogram r) disagrees = activeCount r ∧ tally (histogram r) gains = plusCount r := by
  rw [tally_histogram, tally_histogram]
  exact ⟨Finset.sum_congr rfl fun i _ => (flags (r i)).1,
    Finset.sum_congr rfl fun i _ => (flags (r i)).2⟩

/-- Reading the histogram gives the same result as scanning the run. -/
theorem tableDecision_records {n : ℕ} (r : Fin n → Shot) :
    tableDecision n (histogram r) = some true ↔ r ∈ signReject n := by
  rw [tableDecision, histogram_total, ite_eq_left rfl, (tally_counts r).1, (tally_counts r).2,
    Option.some.injEq, signReject_iff]

/-- The histogram interface refuses precisely the wrong total. -/
theorem tableDecision_none (n : ℕ) (H : Shot → ℕ) :
    tableDecision n H = none ↔ (∑ s, H s) ≠ n := by
  unfold tableDecision
  split <;> simp_all

/-- Equality of events transfers the error bounds to the integer
calculation on the 36 totals under any trial law. -/
theorem tableReject_eq (n : ℕ) :
    {r : Fin n → Shot | tableDecision n (histogram r) = some true} = signReject n :=
  Set.ext fun r => tableDecision_records r


end
end PhyslibColdAtoms.Scattering.BellLaw
