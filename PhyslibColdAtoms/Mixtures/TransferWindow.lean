/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactModes
import PhyslibColdAtoms.Scattering.TransferInnerCube
import PhyslibColdAtoms.Scattering.TransferTail

/-!
# Energy gaps in a range of momentum transfers

## Overview

For incident relative wave vector K the kinetic energy change has a term
linear in the transfer and another quadratic in it. The linear terms
cancel for two opposite transfers. Thus at least one of the two nearest
sites on any axis has a positive energy gap.

Outside a cube through R the quadratic term dominates when R is at least
four times the incident wave number. Within the cube through Q/4 the
transfer has length at most Q if the spacing is small enough. The two
estimates bound the gaps on the difference of these cubes.

## Key results

* `transferGap_outer_lower` gives a positive lower bound outside the cube
  through R.
* `transferGap_inner_upper` bounds the gap by a multiple of Q² inside the
  cube through Q/4.
* `transferGap_add_neg` evaluates the sum of two opposite gaps.
* `exists_pos_transferGap_of_covers` finds a retained transfer of positive
  gap even at zero incident momentum.

## Hypotheses

The gap estimates use positive reduced mass μ and lattice spacing h.
The lower bound requires R > 0 and 4‖K‖ ≤ R. The upper bound uses h ≤ Q/4
and ‖K‖ ≤ Q. For existence it suffices to cover every nonzero transfer of
length at most Q with Q ≥ h.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Scattering Scattering.RelativeStates
open Bogoliubov (kinetic kinetic_nonneg)

variable {μ h Q R : ℝ} {K : Space3} {q : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)}

/-- At sites outside the rounded cube through R the gap is at least half
the kinetic energy at wave number R. -/
theorem transferGap_outer_lower (hμ : 0 < μ) (hh : 0 < h) (hR : 0 < R)
    (hK : 4 * ‖K‖ ≤ R) (hq : q ∉ cutoffCube h R) :
    ℏ ^ 2 * R ^ 2 / (4 * μ) ≤ transferGap μ K h q := by
  have hr : R < ‖point h q‖ := lt_of_not_ge fun he => hq (mem_cutoffCube_of_norm_le hh he)
  refine le_trans ?_ (kinetic_gap_lower hμ (hK.trans hr.le))
  gcongr

/-- Inside the rounded cube through Q/4 the final wave number is at most
2Q if the initial wave number is at most Q. -/
theorem transferGap_inner_upper (hμ : 0 < μ) (hh : 0 < h) (hmesh : h ≤ Q / 4)
    (hK : ‖K‖ ≤ Q) (hq : q ∈ cutoffCube h (Q / 4)) :
    transferGap μ K h q ≤ (2 * ℏ ^ 2 / μ) * Q ^ 2 := by
  have hn : ‖K + point h q‖ ≤ 2 * Q := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add hK (norm_point_le_of_mem_innerCube hh hmesh hq))
  refine (sub_le_self _ (kinetic_nonneg hμ ‖K‖)).trans ?_
  calc
    kinetic μ ‖K + point h q‖ ≤ kinetic μ (2 * Q) := by unfold kinetic; gcongr
    _ = _ := by unfold kinetic; ring

/-- **Opposite transfers.** Their energy gaps add to twice the kinetic
energy of the transfer, independently of the incident motion. -/
theorem transferGap_add_neg (μ : ℝ) (K : Space3) (h : ℝ) (q : Fin 3 → ℤ) :
    transferGap μ K h q + transferGap μ K h (-q) = ℏ ^ 2 * ‖point h q‖ ^ 2 / μ := by
  have hn : point h (-q) = -point h q := by ext i; simp [point]
  rw [transferGap, transferGap, hn, ← sub_eq_add_neg]
  calc
    _ = ℏ ^ 2 / (2 * μ) *
        (‖K + point h q‖ ^ 2 + ‖K - point h q‖ ^ 2 - 2 * ‖K‖ ^ 2) := by
      unfold kinetic
      ring
    _ = _ := by rw [parallelogram_law_with_norm ℝ]; ring

/-- Covering just the first shell of axial neighbours already gives a
transfer of strictly positive gap for any incident relative wave vector. -/
theorem exists_pos_transferGap_of_covers (hμ : 0 < μ) (hh : 0 < h) (hQ : h ≤ Q)
    (hS : Covers h Q S) : ∃ q ∈ S, 0 < transferGap μ K h q := by
  let a : Fin 3 → ℤ := Pi.single 0 1
  have ha : a ≠ 0 := by simp [a]
  have hn : ‖point h a‖ = h := by
    have he : point h a = EuclideanSpace.single 0 h := by
      ext i
      by_cases hi : i = 0 <;> simp [point, a, hi]
    rw [he, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hh]
  have hm : point h (-a) = -point h a := by ext i; simp [point]
  have hs : 0 < transferGap μ K h a + transferGap μ K h (-a) := by
    rw [transferGap_add_neg, hn]
    have := ℏ_pos
    positivity
  by_cases hp : 0 < transferGap μ K h a
  · exact ⟨a, hS a ha (hn.trans_le hQ), hp⟩
  exact ⟨-a, hS (-a) (neg_ne_zero.mpr ha) (by rwa [hm, norm_neg, hn]), by linarith⟩

end PhyslibColdAtoms.Mixtures.Contact
