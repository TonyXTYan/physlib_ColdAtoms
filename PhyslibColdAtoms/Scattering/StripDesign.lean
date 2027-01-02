/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickReadout

/-!
# Momentum strips with variable flight time, width and count

## Overview

With a fixed kick, the difference of squared momenta is affine in the
sheared coordinate. At flight time t each full turn of the relative free
phase shifts the centre along the first axis by 4π/t. A phase tolerance
h gives a strip of full width 4h/t in that coordinate. The other two
widths stay at 1/50. A single inequality on the outermost edge keeps all
the selected inputs within the pulse's detuning range.

## Key results

* `StripDesign.detuning_iff` proves that the outer-edge constraint is exact.
* `StripDesign.peak_detuning` shows the greatest detuning is attained.
* `StripDesign.selection` supplies a filter for the calibrated pulse.
* `StripDesign.mem_iff` describes the integer turn and phase error.
* `StripDesign.energy` bounds the kinetic difference over every strip.
* `StripDesign.volume_eq` counts all strips, including the central one.

## Hypotheses

The residual phase half-width is positive and at most 0.3 radians.
The turn range is symmetric about zero. The kinetic coefficient is one. The detuning condition includes
both edges of the outermost strips.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
open scoped Function
noncomputable section

/-- Parameters of a finite collection of parallel strips at full turns
of the relative free phase. -/
structure StripDesign where
  /-- Time between release and the start of the pulse. -/
  time : ℝ
  /-- Largest allowed absolute residual phase, in radians. -/
  width : ℝ
  /-- Largest allowed absolute turn number. There are 2r + 1 strips. -/
  radius : ℕ
  /-- Nonempty interior in the phase coordinate. -/
  positive : 0 < width
  /-- The half-width is small compared with a full turn. -/
  narrow : width ≤ 0.3
  /-- Even the outer edge has scaled detuning at most 0.0001. -/
  fits : 2 * Real.pi * (radius : ℝ) + width ≤ time / 320000

namespace StripDesign

variable (D : StripDesign) {k : Space3} {m n : ℤ}

/-- The flight time is strictly positive. -/
lemma time_pos : 0 < D.time := by
  have hr : 0 ≤ 2 * Real.pi * (D.radius : ℝ) := by positivity
  linarith only [hr, D.positive, D.fits]

/-- The upper edge may never exceed the pulse tolerance, even in the
absence of side strips. -/
lemma width_le : D.width ≤ D.time / 320000 :=
  (le_add_of_nonneg_left (by positivity)).trans D.fits

/-- The chosen turn numbers, including both endpoints. -/
def turns : Finset ℤ := Finset.Icc (-(D.radius : ℤ)) (D.radius : ℤ)

/-- First-input strip centred on the m-th full turn. -/
def strip (m : ℤ) : Set Space3 :=
  kickCell (4 * Real.pi * (m : ℝ) / D.time) (2 * D.width / D.time) (1 / 100)

/-- The strip is a measurable set of labels. -/
lemma measurable_strip (m : ℤ) : MeasurableSet (D.strip m) :=
  measurableSet_kickCell _ _ _

/-- The phase condition on one turn in the sheared coordinates. -/
theorem mem_strip :
    k ∈ D.strip m ↔
      |D.time * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ D.width ∧
      |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100 := by
  rw [strip, mem_kickCell, kickQ_energy_diff]
  apply and_congr_left'
  rw [abs_le, abs_le]
  have ht := D.time_pos
  field_simp
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- One radian around each full turn still separates the turns.
This leaves room for opposite shifts of the local filters. -/
theorem turn_unique {x : ℝ} (hm : |x - 2 * Real.pi * m| ≤ 1)
    (hn : |x - 2 * Real.pi * n| ≤ 1) : m = n := by
  by_contra hmn
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp hn
  have h : 1 ≤ |(m : ℝ) - n| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  have hgap := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos] at hgap
  have he : |Real.pi * ((m : ℝ) - n)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  linarith only [he, hgap, Real.pi_gt_three]

/-- A shared momentum label cannot describe separate turns. -/
theorem disjoint : Pairwise (Disjoint on D.strip) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro k hm hn
  have hb : D.width ≤ 1 := by linarith only [D.narrow]
  exact hmn (turn_unique ((D.mem_strip.mp hm).1.trans hb) ((D.mem_strip.mp hn).1.trans hb))

/-- Candidate labels before imposing the pulse's detuning limit. -/
def candidates (t h : ℝ) (r : ℕ) : Set Space3 :=
  {k | ∃ m : ℤ, (-(r : ℤ) ≤ m ∧ m ≤ (r : ℤ)) ∧
    |t * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ h ∧
    |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100}

private theorem candidate_peak {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (r : ℕ) :
    IsGreatest ((fun k => |kickDetuning k|) '' candidates t h r)
      (32 * ((2 * Real.pi * r + h) / t)) := by
  constructor
  · let a := (2 * Real.pi * r + h) / t
    let k := (1 / 4 + 2 * a) • (haloAxis 0 : Space3)
    have he : ‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2 = a := by
      rw [kickQ_energy_diff]
      norm_num [k, haloAxis, PiLp.single_apply]
    refine ⟨k, ⟨r, by omega, ?_, ?_, ?_⟩, ?_⟩
    · rw [he, Int.cast_natCast, show t * a - 2 * Real.pi * r = h by
        unfold a; field_simp; ring]
      exact (abs_of_nonneg hh).le
    · norm_num [k, haloAxis, PiLp.single_apply]
    · norm_num [k, haloAxis, PiLp.single_apply]
    · change |kickDetuning k| = 32 * a
      rw [kickDetuning, he, abs_of_nonneg (by unfold a; positivity)]
  · rintro _ ⟨k, ⟨m, ⟨ha, hb⟩, hp, _⟩, rfl⟩
    have h₁ : -(r : ℝ) ≤ m := by exact_mod_cast ha
    have h₂ : (m : ℝ) ≤ r := by exact_mod_cast hb
    obtain ⟨h₃, h₄⟩ := abs_le.mp hp
    change |kickDetuning k| ≤ _
    rw [kickDetuning, abs_mul, abs_of_pos (show (0 : ℝ) < 32 by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [le_div_iff₀ ht, ← abs_of_pos ht, ← abs_mul, abs_le]
    constructor <;> linarith only [h₃, h₄, mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le,
      mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]

/-- The outer-edge constraint is both necessary and sufficient for
every candidate label to lie in the certified detuning range. -/
theorem detuning_iff {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (r : ℕ) :
    (∀ k ∈ candidates t h r, |kickDetuning k| ≤ 0.0001) ↔
      2 * Real.pi * r + h ≤ t / 320000 := by
  have hp := candidate_peak ht hh r
  have he : 32 * ((2 * Real.pi * r + h) / t) ≤ 0.0001 ↔
      2 * Real.pi * r + h ≤ t / 320000 := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    constructor <;> intro h <;> linarith
  rw [← he]
  constructor
  · intro hall
    obtain ⟨k, hk, hpeak⟩ := hp.1
    rw [← hpeak]
    exact hall k hk
  · exact fun h k hk => (hp.2 ⟨k, hk, rfl⟩).trans h

private lemma turn_detuning (hm : m ∈ D.turns) (hk : k ∈ D.strip m) :
    |kickDetuning k| ≤ 0.0001 :=
  (detuning_iff D.time_pos D.positive.le D.radius).mpr D.fits k
    ⟨m, Finset.mem_Icc.mp hm, D.mem_strip.mp hk⟩

private lemma turn_energy (hm : m ∈ D.turns) (hk : k ∈ D.strip m) :
    |‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2| ≤ 1 / 320000 := by
  have he := D.turn_detuning hm hk
  rw [kickDetuning, abs_mul, abs_of_pos (show (0 : ℝ) < 32 by norm_num)] at he
  linarith only [he]

/-- Each selected turn is inside the original transverse ball. -/
lemma strip_subset (hm : m ∈ D.turns) : D.strip m ⊆ transverseRegion := by
  intro k hk
  have he := D.turn_energy hm hk
  obtain ⟨_, hy, hz⟩ := D.mem_strip.mp hk
  refine transverse_box ?_ hy hz
  rw [kickQ_energy_diff, abs_le] at he
  rw [abs_le] at hy ⊢
  constructor <;> linarith

/-- The filter selects all the chosen turns with the same local kick. -/
def selection : KickSelection where
  labels := ⋃ m ∈ D.turns, D.strip m
  measurable := Finset.measurableSet_biUnion _ fun m _ => D.measurable_strip m
  subset := iUnion₂_subset fun _ hm => D.strip_subset hm
  detuning := by
    intro k hk
    obtain ⟨m, hm, hk⟩ := mem_iUnion₂.mp hk
    exact D.turn_detuning hm hk

/-- Membership is equivalent to a residual phase condition at a chosen
turn and the two transverse bounds. -/
theorem mem_iff :
    k ∈ D.selection.labels ↔ ∃ m : ℤ, (-(D.radius : ℤ) ≤ m ∧ m ≤ (D.radius : ℤ)) ∧
      |D.time * (‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2) - 2 * Real.pi * m| ≤ D.width ∧
      |k 1| ≤ 1 / 100 ∧ |k 2| ≤ 1 / 100 := by
  simp only [selection, mem_iUnion₂, turns, Finset.mem_Icc, D.mem_strip, exists_prop]

/-- The outer edge of the highest turn realises the maximum absolute
detuning, including when the design saturates the pulse tolerance. -/
theorem peak_detuning :
    IsGreatest ((fun k => |kickDetuning k|) '' D.selection.labels)
      (32 * ((2 * Real.pi * D.radius + D.width) / D.time)) := by
  have he : D.selection.labels = candidates D.time D.width D.radius :=
    Set.ext fun _ => D.mem_iff
  rw [he]
  exact candidate_peak D.time_pos D.positive.le _

/-- Uniform bound on kinetic energy differences, including both edges. -/
theorem energy (hk : k ∈ D.selection.labels) :
    |‖k‖ ^ 2 - ‖k + kickQ‖ ^ 2| ≤ 1 / 320000 := by
  obtain ⟨m, hm, hk⟩ := mem_iUnion₂.mp hk
  exact D.turn_energy hm hk

/-- Equal-volume subsets of the selected strips add without overlap. -/
theorem sum_volume (U : ℤ → Set Space3) (hu : ∀ m, U m ⊆ D.strip m)
    (hm : ∀ m, MeasurableSet (U m)) {v : ℝ} (hv : ∀ m, volume.real (U m) = v) :
    volume.real (⋃ m ∈ D.turns, U m) = (2 * (D.radius : ℝ) + 1) * v := by
  have hf (m : ℤ) (h : m ∈ D.turns) : volume (U m) ≠ ⊤ :=
    ((measure_mono ((hu m).trans (D.strip_subset h))).trans_lt volume_transverseRegion_lt_top).ne
  have hd {m n : ℤ} (h : m ≠ n) : Disjoint (U m) (U n) :=
    (D.disjoint h).mono (hu _) (hu _)
  rw [measureReal_biUnion_finset (fun _ _ _ _ h => hd h) (fun m _ => hm m) hf]
  simp only [hv, Finset.sum_const, turns, Int.card_Icc, nsmul_eq_mul]
  rw [show ((D.radius : ℤ) + 1 - -(D.radius : ℤ)).toNat = 2 * D.radius + 1 by omega]
  push_cast
  ring

/-- Each strip has the same label volume, independent of the turn. -/
lemma strip_volume (m : ℤ) : volume.real (D.strip m) = 0.0016 * D.width / D.time := by
  have ht := D.time_pos
  have hw := D.positive
  rw [strip, kickCell_volume _ (by positivity) (by norm_num)]
  ring

/-- The volume is proportional to the number of strips and their phase
half-width, and inversely proportional to flight time. -/
theorem volume_eq :
    volume.real D.selection.labels =
      0.0016 * D.width * (2 * (D.radius : ℝ) + 1) / D.time := by
  change volume.real (⋃ m ∈ D.turns, D.strip m) = _
  rw [D.sum_volume D.strip (fun _ => Subset.rfl) D.measurable_strip D.strip_volume]
  ring

end StripDesign

end

end PhyslibColdAtoms.Scattering
