/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickEnergy

/-!
# Momentum strips separated by full turns of the free phase

## Overview

One kick pairs each momentum with its translate. At a fixed flight time
the difference in kinetic phases can be small modulo a whole number of
turns even away from equal kinetic energies. Translate the original
window along the first axis, keeping its volume and the kick fixed.
At time 10⁹ the 901 strips centred on turns −450 through 450 fit inside
the detuning range of the square pulse.

## Key results

* `mem_phaseStrip` identifies each translate by its free phase error.
* `phaseWindow_volume` counts the disjoint strips exactly.
* `phaseWindow_detuning` bounds the detuning on the entire selection.
* `phaseWindow_rung_unique` rules out duplicate labels across strips.
* `phaseWindow_weight` bounds the incident shell weight in the first window.

## Hypotheses

The free kinetic coefficient is one. Both masses are one and total
momentum is zero for the interpretation as opposite local kicks. The
phase condition is specific to time 10⁹. The weight estimate uses the
incident shell profile. The collision and the Bell score require
additional estimates on both complex amplitudes after the flight.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
open scoped Function
noncomputable section

private def stripShift (m : ℤ) : Space3 :=
  (4 * Real.pi * (m : ℝ) / 1000000000) • (haloAxis 0 : Space3)

/-- Translate the central window to the m-th full turn of the free phase. -/
def phaseStrip (m : ℤ) : Set Space3 :=
  (fun k => k - stripShift m) ⁻¹' kickWindow

/-- At the design time the phase differs from a whole number of turns by
at most 0.01 radians. The two other coordinates are unchanged. -/
theorem mem_phaseStrip {m : ℤ} {k : Space3} :
    k ∈ phaseStrip m ↔
      |1000000000 * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ 0.01 ∧
      |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100 := by
  rw [kickQ_energy_diff]
  norm_num [phaseStrip, kickWindow, stripShift, haloAxis, PiLp.single_apply]
  intro _ _
  rw [abs_le, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The zero turn recovers the original window. -/
theorem phaseStrip_zero : phaseStrip 0 = kickWindow := by
  simp [phaseStrip, stripShift]

/-- Translation preserves measurability. -/
theorem measurableSet_phaseStrip (m : ℤ) : MeasurableSet (phaseStrip m) :=
  measurableSet_kickWindow.preimage (measurePreserving_sub_right volume (stripShift m)).measurable

/-- Every strip has the central window's volume. -/
theorem phaseStrip_volume (m : ℤ) : volume.real (phaseStrip m) = volume.real kickWindow := by
  rw [phaseStrip, Measure.real, Measure.real,
    (measurePreserving_sub_right volume (stripShift m)).measure_preimage
      measurableSet_kickWindow.nullMeasurableSet]

/-- Distinct turns are separated even at the edges of the closed strips. -/
theorem phaseStrip_disjoint : Pairwise (Disjoint on phaseStrip) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro k hm hn
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp (mem_phaseStrip.mp hm).1
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp (mem_phaseStrip.mp hn).1
  have h : 1 ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  have hgap := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos] at hgap
  have he : |Real.pi * ((m : ℝ) - n)| ≤ 0.01 := by
    rw [abs_le]
    constructor <;> linarith
  linarith only [he, hgap, Real.pi_gt_three]

/-- The first input consists of all strips from turn −450 through turn 450. -/
def phaseWindow : Set Space3 := ⋃ m ∈ Finset.Icc (-450 : ℤ) 450, phaseStrip m

/-- Membership records the turn and its two bounds. -/
theorem mem_phaseWindow {k : Space3} :
    k ∈ phaseWindow ↔ ∃ m : ℤ, (-450 ≤ m ∧ m ≤ 450) ∧ k ∈ phaseStrip m := by
  simp [phaseWindow]

/-- The combined filter is measurable. -/
theorem measurableSet_phaseWindow : MeasurableSet phaseWindow :=
  Finset.measurableSet_biUnion _ fun m _ => measurableSet_phaseStrip m

/-- The change of squared momentum stays below 2.83 × 10⁻⁶ across the union. -/
theorem phaseWindow_energy {k : Space3} (hk : k ∈ phaseWindow) :
    |‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2| ≤ 0.00000283 := by
  obtain ⟨m, hm, h⟩ := mem_phaseWindow.mp hk
  have h₁ : (-450 : ℝ) ≤ m := by exact_mod_cast hm.1
  have h₂ : (m : ℝ) ≤ 450 := by exact_mod_cast hm.2
  obtain ⟨h₃, h₄⟩ := abs_le.mp (mem_phaseStrip.mp h).1
  have hp : Real.pi < 3.142 := by linarith [Real.pi_lt_d4]
  rw [abs_le]
  constructor <;> linarith only [h₃, h₄, hp, mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]

/-- The scaled detuning stays below the pulse tolerance of 0.0001. -/
theorem phaseWindow_detuning {k : Space3} (hk : k ∈ phaseWindow) :
    |kickDetuning k| < 0.000091 := by
  rw [kickDetuning, abs_mul, abs_of_pos (show (0 : ℝ) < 32 by norm_num)]
  linarith [phaseWindow_energy hk]

/-- All first inputs lie inside the same transverse ball. -/
theorem phaseWindow_subset : phaseWindow ⊆ transverseRegion := by
  intro k hk
  have he := phaseWindow_energy hk
  obtain ⟨m, _, hm⟩ := mem_phaseWindow.mp hk
  obtain ⟨_, hy, hz⟩ := mem_phaseStrip.mp hm
  refine transverse_box ?_ hy hz
  rw [kickQ_energy_diff, abs_le] at he
  rw [abs_le] at hy ⊢
  constructor <;> linarith

/-- The combined first window has 901 times the original volume. -/
theorem phaseWindow_volume :
    volume.real phaseWindow = 901 * volume.real kickWindow := by
  have hf (m : ℤ) (hm : m ∈ Finset.Icc (-450 : ℤ) 450) : volume (phaseStrip m) ≠ ⊤ := by
    have hs : phaseStrip m ⊆ phaseWindow := subset_biUnion_of_mem hm
    exact ((measure_mono (hs.trans phaseWindow_subset)).trans_lt volume_transverseRegion_lt_top).ne
  rw [phaseWindow, measureReal_biUnion_finset (fun _ _ _ _ h => phaseStrip_disjoint h)
    (fun m _ => measurableSet_phaseStrip m) hf]
  simp only [phaseStrip_volume, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  norm_num

/-- The two translated inputs are disjoint, including across different strips. -/
theorem phaseWindow_disjoint : Disjoint phaseWindow ((fun k => k + kickQ) '' phaseWindow) := by
  refine transverseRegion_disjoint.mono phaseWindow_subset ?_
  rintro _ ⟨k, hk, rfl⟩
  exact transverse_kick (phaseWindow_subset hk)

/-- Momentum determines the input label and rung throughout the selection. -/
theorem phaseWindow_rung_unique {k l : Space3} {n m : ℤ} (hk : k ∈ phaseWindow)
    (hl : l ∈ phaseWindow) (h : k + (n : ℝ) • kickQ = l + (m : ℝ) • kickQ) :
    k = l ∧ n = m :=
  transverse_rung_unique (phaseWindow_subset hk) (phaseWindow_subset hl) h

/-- A ladder meets the two combined inputs only at rungs zero and one. -/
theorem phaseWindow_rung_mem_iff {k : Space3} (hk : k ∈ phaseWindow) (n : ℤ) :
    k + (n : ℝ) • kickQ ∈ phaseWindow ∪ (fun l => l + kickQ) '' phaseWindow ↔
      n = 0 ∨ n = 1 :=
  transverse_rung_mem_iff phaseWindow_subset hk n

/-- The unnormalised incident shell weight in the first input alone
is at least 901 times the previous single-strip lower bound. -/
theorem phaseWindow_weight :
    901 / 100000000000000 ≤ ∫ k in phaseWindow, ‖shellBeam k‖ ^ 2 := by
  refine le_trans ?_ (shell_weight_on_subset measurableSet_phaseWindow phaseWindow_subset)
  rw [phaseWindow_volume, kickWindow_volume]
  norm_num

end

end PhyslibColdAtoms.Scattering
