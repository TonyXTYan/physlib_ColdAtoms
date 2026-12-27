/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostedWindows
import PhyslibColdAtoms.Scattering.StripDesign

/-!
# Opposite local shifts for a variable strip design

## Overview

A half total momentum can use one thousandth of each half-width of
a strip. In the sheared coordinate this allowance is proportional
to the phase half-width and inversely proportional to flight time.
If both local filters accept, they must agree on the turn. Each
strip still contains a box passing both tests with 99.9% of each
linear dimension, and hence at least 99.7% of its original volume.

## Key results

* `StripDesign.Allowed` describes the half total momenta covered by the design.
* `StripDesign.overlap` gives the joint geometry and retained volume
  needed in the bounds on accepted weight and one-sided detections.

## Hypotheses

The masses are equal. The filters are fixed before the settings are
drawn. Their opposite shifts express laboratory tests in the same
relative momentum coordinate. The estimates are geometric and impose
no uniformity assumption on the distribution of half total momenta.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

variable (D : StripDesign) {k s : Space3} {m : ℤ}

/-- The permitted half total momentum s uses at most one thousandth of
each half-width. The corresponding full shear bound is 0.004h/t. -/
structure Allowed (s : Space3) : Prop where
  /-- Difference of the first two components along the sheared axis. -/
  shear : |s 0 - s 1| ≤ 0.002 * D.width / D.time
  /-- Second laboratory component. -/
  second : |s 1| ≤ 1 / 10 ^ 5
  /-- Third laboratory component. -/
  third : |s 2| ≤ 1 / 10 ^ 5

/-- The half momentum with opposite sign obeys the same bounds. -/
lemma Allowed.neg {D : StripDesign} (hs : D.Allowed s) : D.Allowed (-s) := by
  constructor
  · rw [PiLp.neg_apply, PiLp.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hs.shear
  · simpa using hs.second
  · simpa using hs.third

/-- The allowance for the sheared component is strictly positive. -/
lemma shear_pos : 0 < 0.002 * D.width / D.time := by
  have ht := D.time_pos
  have hw := D.positive
  positivity

/-- The sheared allowance is at most either transverse allowance. -/
lemma shear_le : 0.002 * D.width / D.time ≤ 1 / 10 ^ 5 := by
  rw [div_le_iff₀ D.time_pos]
  linarith only [D.time_pos, D.width_le]

/-- Zero total momentum meets the requirements of every design. -/
lemma allowed_zero : D.Allowed 0 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  simpa using D.shear_pos.le

private lemma turn_after_shift (hs : D.Allowed s) (hk : k + s ∈ D.strip m) :
    |D.time * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ 1 := by
  have hd := (le_div_iff₀ D.time_pos).mp hs.shear
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (s 0 - s 1)) D.time_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (s 0 - s 1)) D.time_pos.le
  have hf := (D.mem_strip.mp hk).1
  simp only [kickQ_energy_diff, PiLp.add_apply, abs_le] at hf ⊢
  constructor <;> linarith only [hf, hd, h₁, h₂, D.narrow]

private lemma nominal (hs : D.Allowed s) : D.selection.joint s ⊆ D.selection.labels := by
  rintro k ⟨hp, hm⟩
  change k + s ∈ (⋃ m ∈ D.turns, D.strip m) at hp
  change k + -s ∈ (⋃ m ∈ D.turns, D.strip m) at hm
  obtain ⟨m, hb, ha⟩ := mem_iUnion₂.mp hp
  obtain ⟨n, _, hc⟩ := mem_iUnion₂.mp hm
  obtain rfl := turn_unique (D.turn_after_shift hs ha) (D.turn_after_shift hs.neg hc)
  refine mem_iUnion₂.mpr ⟨m, hb, ?_⟩
  simp only [strip, mem_kickCell, PiLp.add_apply, PiLp.neg_apply, abs_le] at ha hc ⊢
  rcases ha with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases hc with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma shifted_inside (hs : D.Allowed s) (hk : k + s ∈ D.selection.labels) :
    k ∈ transverseRegion := by
  have hd := D.energy hk
  obtain ⟨_, _, _, hy, hz⟩ := D.mem_iff.mp hk
  simp only [kickQ_energy_diff, PiLp.add_apply, abs_le] at hd hy hz
  have h₁ := abs_le.mp (hs.shear.trans D.shear_le)
  have h₂ := abs_le.mp hs.second
  have h₃ := abs_le.mp hs.third
  have hx : |k 0 - 1/4| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith
  have hy' : |k 1| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith
  have hz' : |k 2| ≤ 0.011 := by rw [abs_le]; constructor <;> linarith
  rw [transverseRegion, Metric.mem_ball, dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, haloAxis, PiLp.single_apply]
  have sq {v : ℝ} (hv : |v| ≤ 0.011) : v^2 ≤ 0.011^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  linarith only [sq hx, sq hy', sq hz']

private def core (m : ℤ) : Set Space3 :=
  kickCell (4 * Real.pi * (m : ℝ) / D.time) (0.999 * (2 * D.width / D.time)) (0.999 / 100)

private lemma core_shift (hs : D.Allowed s) (hk : k ∈ D.core m) : k + s ∈ D.strip m := by
  obtain ⟨ha, hb, hc⟩ := hs
  rw [show 0.002 * D.width / D.time = 0.001 * (2 * D.width / D.time) by ring] at ha
  simp only [core, strip, mem_kickCell, PiLp.add_apply, abs_le] at hk ha hb hc ⊢
  rcases hk with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma core_volume (m : ℤ) :
    volume.real (D.core m) = 0.999 ^ 3 * (0.0016 * D.width / D.time) := by
  have ht := D.time_pos
  have hw := D.positive
  rw [core, kickCell_volume _ (by positivity) (by norm_num)]
  ring

/-- A common inner box survives in every strip. -/
theorem joint_volume (hs : D.Allowed s) :
    0.999 ^ 3 * volume.real D.selection.labels ≤ volume.real (D.selection.joint s) := by
  have hsub (m : ℤ) : D.core m ⊆ D.strip m := by
    intro k hk
    simpa using D.core_shift D.allowed_zero hk
  have hpass : (⋃ m ∈ D.turns, D.core m) ⊆ D.selection.joint s := by
    intro k hk
    obtain ⟨m, hm, hk⟩ := mem_iUnion₂.mp hk
    exact ⟨mem_iUnion₂.mpr ⟨m, hm, D.core_shift hs hk⟩,
      mem_iUnion₂.mpr ⟨m, hm, D.core_shift hs.neg hk⟩⟩
  have hi := (D.nominal hs).trans D.selection.subset
  refine le_trans ?_ (measureReal_mono hpass
    ((measure_mono hi).trans_lt volume_transverseRegion_lt_top).ne)
  rw [D.sum_volume D.core hsub (fun _ => measurableSet_kickCell _ _ _) D.core_volume,
    D.volume_eq]
  exact le_of_eq (by ring)

/-- The two local filters jointly retain at least 99.7% of the label
volume, and their joint labels obey the nominal phase condition. -/
theorem overlap (hs : D.Allowed s) : D.selection.Overlap s := by
  refine ⟨?_, D.nominal hs, ?_⟩
  · rintro k (hp | hm)
    · exact D.shifted_inside hs hp
    · exact D.shifted_inside hs.neg hm
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) measureReal_nonneg)
      (D.joint_volume hs)

end

end PhyslibColdAtoms.Scattering.StripDesign
