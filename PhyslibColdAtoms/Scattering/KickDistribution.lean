/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WholePairTable
import PhyslibQuantumMechanics.Nonlocality.BraggPair

/-!
# Detector outcomes for two Bragg pulses at one momentum offset

## Overview

A pair has amplitudes `u` and `w` on the two incident modes. The detector
table keeps its full weight `‖u‖² + ‖w‖²`, including the events with a
single click or no clicks. This lets us sum weights across offsets without
giving a weakly populated mode the same influence as a strongly populated one.

## Key results

* `kickClicks_law` gives nonnegative weights with the incident total.
* `kickClicks_normalised` gives a probability law at any offset of positive weight.
* `clickProduct_kickClicks` gives the weighted product score, including the
  two single-atom terms that survive when just one detector fires.

## Hypotheses

Each local pulse is certified on its full momentum ladder. A click on rung
one scores `-1`. Any other rung and every missed detection score `+1`.
The two detectors have efficiency 85%, independently of each other, the
settings and the occupied rungs.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg

variable {α β : ℝ} (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ)

/-- The nine click weights after independent losses at one offset. -/
noncomputable def kickClicks : Click → Click → ℝ :=
  lossyProb (17 / 20) (17 / 20) (BraggPair.outcome p q u w)

/-- Every event has nonnegative weight, and all the incident weight is accounted for. -/
theorem kickClicks_law :
    (∀ i j, 0 ≤ kickClicks p q u w i j) ∧
    ∑ i, ∑ j, kickClicks p q u w i j = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp only [kickClicks, lossyProb] <;>
      apply mul_nonneg (by norm_num) <;> repeat' apply Finset.sum_nonneg; intro _ _
    all_goals exact BraggPair.outcome_nonneg p q u w _ _
  · rw [kickClicks, lossyProb_sum]
    simpa only [Fin.sum_univ_two, add_assoc] using (BraggPair.outcome_scores p q u w).1

/-- A positive incident weight is the common denominator for all nine probabilities. -/
theorem kickClicks_normalised (ht : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2) :
    let Q := fun i j => kickClicks p q u w i j / (‖u‖ ^ 2 + ‖w‖ ^ 2)
    (∀ i j, 0 ≤ Q i j) ∧ ∑ i, ∑ j, Q i j = 1 := by
  obtain ⟨hn, hs⟩ := kickClicks_law p q u w
  refine ⟨fun i j => div_nonneg (hn i j) ht.le, ?_⟩
  simp only [← Finset.sum_div, hs, div_self ht.ne']

/-- A double miss contributes the full incident weight times the probability
of two losses. A single miss retains the signed score on the other side. -/
theorem clickProduct_kickClicks :
    clickProduct (kickClicks p q u w) =
      (17 / 20) ^ 2 * BraggPair.jointScore p q u w +
      (17 / 20) * (3 / 20) * (BraggPair.singleScore p u w + BraggPair.singleScore q u w) +
      (3 / 20) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  change trialCorr (17 / 20) (17 / 20) 1 (BraggPair.outcome p q u w) = _
  obtain ⟨hT, hA, hB, hC⟩ := BraggPair.outcome_scores p q u w
  rw [trialCorr_eq, ← hT, ← hA, ← hB, ← hC]
  simp only [Fin.sum_univ_two, corr]
  ring

end PhyslibColdAtoms.Scattering
