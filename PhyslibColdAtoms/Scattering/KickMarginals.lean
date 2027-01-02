/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickDistribution

/-!
# No signalling at a fixed momentum offset

## Overview

The incident weight and each local signed score determine the two local
outcome weights before loss. Independent losses add a third outcome, a
missed atom. All three marginal weights are unchanged if the other station
changes its pulse, even when the incident weight vanishes.

## Key results

* `kickClicks_left` keeps the first marginal fixed when the second pulse changes.
* `kickClicks_right` keeps the second marginal fixed when the first pulse changes.

## Hypotheses

The two incident amplitudes and the local pulse stay fixed. Both remote
pulses meet the calibration bounds, possibly at different target phases.
Each detector has efficiency 85%, independent of the settings, the outcome
and the other detector. All momentum rungs count.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg

variable {α α' β β' : ℝ}

/-- At a fixed offset the unnormalised weight of each first-station event,
including a miss, is independent of the second pulse. -/
theorem kickClicks_left (p : CertifiedPulse α) (q : CertifiedPulse β) (q' : CertifiedPulse β')
    (u w : ℂ) (i : Click) :
    ∑ j, kickClicks p q u w i j = ∑ j, kickClicks p q' u w i j := by
  obtain ⟨ht, ha, _⟩ := BraggPair.outcome_scores p q u w
  obtain ⟨ht', ha', _⟩ := BraggPair.outcome_scores p q' u w
  cases i with
  | none =>
    simp only [kickClicks, Fintype.sum_option, lossyProb, Fin.sum_univ_two]
    linarith only [ht, ht']
  | some i =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [kickClicks, Fintype.sum_option, lossyProb, Fin.sum_univ_two] <;>
      linarith only [ht, ht', ha, ha']

/-- At a fixed offset the unnormalised weight of each second-station event,
including a miss, is independent of the first pulse. -/
theorem kickClicks_right (p : CertifiedPulse α) (p' : CertifiedPulse α') (q : CertifiedPulse β)
    (u w : ℂ) (j : Click) :
    ∑ i, kickClicks p q u w i j = ∑ i, kickClicks p' q u w i j := by
  obtain ⟨ht, _, hb, _⟩ := BraggPair.outcome_scores p q u w
  obtain ⟨ht', _, hb', _⟩ := BraggPair.outcome_scores p' q u w
  cases j with
  | none =>
    simp only [kickClicks, Fintype.sum_option, lossyProb, Fin.sum_univ_two]
    linarith only [ht, ht']
  | some j =>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [kickClicks, Fintype.sum_option, lossyProb, Fin.sum_univ_two] <;>
      linarith only [ht, ht', hb, hb']

end PhyslibColdAtoms.Scattering
