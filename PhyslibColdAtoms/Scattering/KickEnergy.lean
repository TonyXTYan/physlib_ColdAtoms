/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickWindow
import PhyslibQuantumMechanics.Dynamics.BraggLadder

/-!
# The kinetic energies of the two Bragg ladders

## Overview

For each momentum in the first window, the local ladders start at `k` and
`-k` and run in opposite directions. Both have the same kinetic energies.
Subtract the mean of the first two energies and multiply by 64 to use
the frequency convention of the one-dimensional Bragg splitter.

## Key results

* `kick_energy` and `kick_energy_neg` identify the frequency at every rung.
* `kickDetuning_le` verifies the detuning tolerance of `0.0001` throughout
  the first window.
* `kick_rung_unique` gives each momentum on the ladders a unique starting
  point in the first window and a unique integer rung.

## Hypotheses

The atoms have mass one, the total momentum is zero and ħ is one. The
rescaling concerns kinetic frequencies. The drive strength and duration
must use the corresponding units when applying a pulse estimate.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics.Bragg

/-- Signed frequency difference between rungs zero and one in the rescaled units. -/
noncomputable def kickDetuning (k : Space3) : ℝ := 32 * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2)

/-- The two-rung detuning varies continuously across the ladder labels. -/
theorem continuous_kickDetuning : Continuous kickDetuning := by
  unfold kickDetuning
  fun_prop

/-- The incident window fits inside the certified detuning range. -/
theorem kickDetuning_le {k : Space3} (hk : k ∈ kickWindow) : |kickDetuning k| ≤ 0.0001 := by
  rw [kickDetuning, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  linarith only [kickWindow_energy hk]

/-- The longitudinal offset in the Bragg frequency convention has the opposite sign. -/
theorem kick_doppler (k : Space3) :
    dopplerDetuning 1 (1/2) 2 (-kickDetuning k / 4) = kickDetuning k := by
  unfold dopplerDetuning
  ring

/-- Alice's kinetic frequencies in units of 1/64, measured from the mean
of the energies of rungs zero and one. -/
theorem kick_energy (k : Space3) (n : ℤ) :
    64 * (‖k + (n : ℝ) • kickQ‖ ^ 2 / 2 - (‖k‖ ^ 2 + ‖k + kickQ‖ ^ 2) / 4) =
      braggFreq 1 (1/2) 2 (-kickDetuning k / 4) n := by
  unfold braggFreq kickDetuning
  rw [norm_add_sq_real k (_ • _), norm_add_sq_real k kickQ, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, kickQ_norm_sq]
  ring

/-- Bob starts at the opposite momentum and receives the opposite kick. -/
theorem kick_energy_neg (k : Space3) (n : ℤ) :
    64 * (‖-k + (n : ℝ) • (-kickQ)‖ ^ 2 / 2 - (‖-k‖ ^ 2 + ‖-k + -kickQ‖ ^ 2) / 4) =
      braggFreq 1 (1/2) 2 (-kickDetuning k / 4) n := by
  rw [smul_neg, ← neg_add, ← neg_add, norm_neg, norm_neg, norm_neg]
  exact kick_energy k n

/-- Distinct ladder labels cannot name the same momentum. Two starting
points are less than 1/16 apart, while one kick already exceeds that. -/
theorem transverse_rung_unique {k l : Space3} {n m : ℤ}
    (hk : k ∈ transverseRegion) (hl : l ∈ transverseRegion)
    (h : k + (n : ℝ) • kickQ = l + (m : ℝ) • kickQ) : k = l ∧ n = m := by
  have h₁ := Metric.mem_ball.mp hk
  have h₂ := Metric.mem_ball.mp hl
  have hd : ‖k - l‖ < 1 / 16 := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right k l ((1 / 4 : ℝ) • (haloAxis 0 : Space3))).trans_lt (by linarith only [h₁, h₂])
  have he : k - l = ((m : ℝ) - n) • kickQ := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
  have hnm : n = m := by
    by_contra hn
    have hg : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hn))
    have hq : (1 / 16 : ℝ) < ‖kickQ‖ := by nlinarith [kickQ_norm_sq, norm_nonneg kickQ]
    rw [he, norm_smul, Real.norm_eq_abs] at hd
    exact hd.not_ge (hq.le.trans (le_mul_of_one_le_left (norm_nonneg _) hg))
  rw [hnm] at h
  exact ⟨add_right_cancel h, hnm⟩

/-- The central window inherits uniqueness of the momentum ladder labels. -/
theorem kick_rung_unique {k l : Space3} {n m : ℤ} (hk : k ∈ kickWindow) (hl : l ∈ kickWindow)
    (h : k + (n : ℝ) • kickQ = l + (m : ℝ) • kickQ) : k = l ∧ n = m :=
  transverse_rung_unique (kickWindow_subset hk) (kickWindow_subset hl) h

/-- A mode of a ladder belongs to the two input windows precisely at rungs zero and one. -/
theorem transverse_rung_mem_iff {W : Set Space3} (hs : W ⊆ transverseRegion)
    {k : Space3} (hk : k ∈ W) (n : ℤ) :
    k + (n : ℝ) • kickQ ∈ W ∪ (fun l => l + kickQ) '' W ↔ n = 0 ∨ n = 1 := by
  constructor
  · rintro (h | ⟨l, hl, he⟩)
    · exact Or.inl (transverse_rung_unique (m := 0) (hs hk) (hs h) (by simp)).2
    · exact Or.inr (transverse_rung_unique (m := 1) (hs hk) (hs hl) (by simpa using he.symm)).2
  · rintro (rfl | rfl)
    · left
      simpa using hk
    · right
      exact ⟨k, hk, by simp⟩

/-- Only rungs zero and one lie in the two central input windows. -/
theorem kick_rung_mem_iff {k : Space3} (hk : k ∈ kickWindow) (n : ℤ) :
    k + (n : ℝ) • kickQ ∈ kickWindow ∪ (fun l => l + kickQ) '' kickWindow ↔ n = 0 ∨ n = 1 :=
  transverse_rung_mem_iff kickWindow_subset hk n

end PhyslibColdAtoms.Scattering
