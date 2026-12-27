/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.PhaseBudget
import PhyslibColdAtoms.Mixtures.PhaseRemainder
import PhyslibColdAtoms.Scattering.TransferShells
import PhyslibColdAtoms.Scattering.TransferTail

/-!
# Bounding the sum of phase weights

## Overview

Separate a fixed neighbourhood of the incident mode from the large
transfers. The inner cube has a bounded number of labels per unit volume
and each weight is at most t/(2ħ). Outside it the kinetic energy gap
grows at least quadratically with the transfer length. The inverse
squares on successive cubical shells cost at most a constant per shell.

After division by volume this gives a term proportional to time and
a term proportional to the cut-off. The estimate also allows transfers
outside the cut-off cube. Each such site contributes at most a constant
times 1/Q².

## Key results

* `phaseBound_tail_le` gives a time-independent bound at large transfer.
* `phaseSum_volume_le` bounds the sum per unit volume for an arbitrary
  finite set satisfying the count bound.
* `phaseCost_le` controls the cost of the squared remainder without
  summing over the modes.

## Hypotheses

Take positive masses, side length L, time t and comparison scales R and Q.
The radius R is at least four times the incident relative wave number.
D bounds the number of sites divided by (LQ)³, counting zero once in the
cost estimate. No assumption about coverage of the low transfers is
needed for the remainder alone.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Real Scattering Scattering.RelativeStates
open PhyslibQuantumMechanics.Dynamics.Transitions

variable {μ L t Q R D : ℝ} {K : Space3} {A : Finset (Fin 3 → ℤ)}

/-- **Phase bound outside the low-energy region.** For a nonzero
transfer of length at least 4‖K‖ the gap is positive and the weight
is bounded by 8μ/ħ² times the inverse squared transfer length. -/
theorem phaseBound_tail_le (hμ : 0 < μ) (h t : ℝ) {q : Fin 3 → ℤ}
    (hK : 4 * ‖K‖ ≤ ‖point h q‖) (hq : 0 < ‖point h q‖) :
    phaseBound ℏ (t / 2) (transferGap μ K h q) ≤ 8 * μ / ℏ ^ 2 * (1 / ‖point h q‖ ^ 2) := by
  have := ℏ_pos
  have he : ℏ ^ 2 * ‖point h q‖ ^ 2 / (4 * μ) ≤ transferGap μ K h q :=
    kinetic_gap_lower hμ hK
  have hp : 0 < transferGap μ K h q := lt_of_lt_of_le (by positivity) he
  refine (phaseBound_le_gap _ _ hp.ne').trans ?_
  rw [abs_of_pos hp]
  refine (div_le_div_of_nonneg_left zero_le_two (by positivity) he).trans_eq ?_
  field_simp
  ring

private lemma phaseSum_split (hμ : 0 < μ) {h : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (hR : 0 < R) (hK : 4 * ‖K‖ ≤ R) (A : Finset (Fin 3 → ℤ)) :
    phaseSum μ K h t A ≤
      (cutoffCube h R).card * (t / 2 / ℏ) +
        8 * μ / ℏ ^ 2 * ∑ q ∈ A, 1 / ‖point h q‖ ^ 2 := by
  unfold phaseSum
  rw [← Finset.sum_inter_add_sum_sdiff A (cutoffCube h R)]
  apply add_le_add
  · refine (phaseSum_le_time μ K h t (A ∩ cutoffCube h R)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
      (div_nonneg (by positivity) ℏ_nonneg)
  · rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset (t := cutoffCube h R)) (fun _ _ _ => by positivity))
    refine Finset.sum_le_sum fun q hq => ?_
    have hp : R < ‖point h q‖ := lt_of_not_ge fun he =>
      (Finset.mem_sdiff.mp hq).2 (mem_cutoffCube_of_norm_le hh he)
    exact phaseBound_tail_le hμ h t (hK.trans hp.le) (hR.trans hp)

/-- **Bound per unit volume.** Use the time estimate inside a cube
through R, the gap estimate elsewhere and a count bound at scale Q.
The two radii need not agree. -/
theorem phaseSum_volume_le (hμ : 0 < μ) (hL : 0 < L) (ht : 0 ≤ t) (hQ : 0 < Q)
    (hR : 0 < R) (hK : 4 * ‖K‖ ≤ R) (hD : (A.card : ℝ) / (L * Q) ^ 3 ≤ D) :
    phaseSum μ K (2 * π / L) t A / L ^ 3 ≤ phaseSumBound μ L t Q R D := by
  have := ℏ_pos
  refine (div_le_div_of_nonneg_right (phaseSum_split hμ (div_pos two_pi_pos hL) ht hR hK A)
    (pow_pos hL 3).le).trans ?_
  rw [add_div, phaseSumBound]
  refine add_le_add ?_ ?_
  · rw [← div_mul_eq_mul_div]
    refine (mul_le_mul_of_nonneg_right (cutoffCube_volume_le hL hR) (by positivity)).trans_eq ?_
    ring
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (sum_inv_sq_volume_le hL hQ hD) (by positivity)).trans_eq ?_
    ring

/-- **Perturbation cost for a finite set of transfers.** The bound uses
only the physical parameters and a bound D on the normalised site count. -/
theorem phaseCost_le {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (ht : 0 < t)
    (hQ : 0 < Q) (hR : 0 < R) (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    (hK : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R)
    (hD : ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤ D) :
    perturbationCost L t ε (phaseRemainder m₁ m₂ L g t p i S) ≤
      phaseCostBound (reducedMass m₁ m₂) L t Q R D g ε := by
  have hw := phaseSum_volume_le (reducedMass_pos h₁ h₂) hL ht.le hQ hR hK hD
  have hn := phaseSum_nonneg (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
    (2 * π / L) ht.le (insert (0 : Fin 3 → ℤ) S)
  have hd : 0 ≤ D := le_trans (by positivity) hD
  rw [phaseCost_factor m₁ m₂ hL ht hQ, phaseCostBound]
  gcongr

end PhyslibColdAtoms.Mixtures.Contact
