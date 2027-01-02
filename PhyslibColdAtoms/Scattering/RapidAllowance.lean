/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidSettling

/-!
# Using the endpoint estimate on the moving strips

## Overview

Divide the squared radial error by 50,000 and add the entire initial
preparation uncertainty in norm. Dividing by the square root of the
nominal volume gives two terms. For volume share u the flight term is
proportional to the inverse square root of t⁷u. The preparation term
is independent of t for a fixed u.

## Key results

* `StripDesign.rapid` gives a certified local allowance for any design.
* `StripDesign.rapid_lower` gives a necessary cost comparison for a
  single strip covering any fraction of the detuning interval.
* `StripDesign.rapid_at_full` simplifies the cost at full coverage.

## Hypotheses

Use the same hard sphere of unit radius, unit masses, ℏ = 1 and
common relative preparation within 10⁻⁹ in L² of the correlated shell.
The slab containing the selected momenta includes both translated
rungs and both shifts. Only the nominal error needs radial symmetry.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

/-- The coefficient after dividing the global estimate by 50,000
and by the full first-input volume 5 × 10⁻⁹. -/
def radialFactor (t : ℝ) : ℝ :=
  if 1000 ≤ t then 33280000000000 else 5120000000000000

private lemma radialFactor_lower (t : ℝ) : 33280000000000 ≤ radialFactor t := by
  unfold radialFactor
  split <;> norm_num

private lemma radialFactor_bound {t : ℝ} (ht : 0 < t) :
    shellDistance t ^ 2 ≤ radialFactor t / (4000 * t ^ 7) := by
  unfold radialFactor
  split
  · next h =>
      exact (shellDistance_seventh_late h).trans_eq (by ring)
  · exact (shellDistance_seventh ht).trans_eq (by ring)

variable (D : StripDesign)

/-- Root mean square allowance from finite flight, per unit label volume. -/
def flightRoot : ℝ := √(radialFactor D.time / (D.time ^ 7 * D.share))

/-- Root mean square allowance from the preparation, per unit label volume. -/
def inputRoot : ℝ := √(2 / (10 ^ 10 * D.share))

private lemma flightRoot_sq : D.flightRoot ^ 2 = radialFactor D.time / (D.time ^ 7 * D.share) := by
  have ht := D.time_pos
  have hu := D.share_pos
  have hr : 0 < radialFactor D.time := lt_of_lt_of_le (by norm_num) (radialFactor_lower _)
  exact Real.sq_sqrt (by positivity)

private lemma volume_pos : 0 < volume.real D.selection.labels := by
  have := D.share_pos
  rw [D.volume_share]
  positivity

private lemma preparation :
    D.inputRoot * √(volume.real D.selection.labels) = 1 / 1000000000 := by
  have hu := D.share_pos
  have hi : 0 ≤ D.inputRoot := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, Real.sq_sqrt D.volume_pos.le, D.volume_share, inputRoot,
    Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

/-- The inverse seventh power bound contributes only to the radial
part of the error on the slab. -/
def rapid : D.Allowance where
  cost := (D.flightRoot + D.inputRoot) ^ 2
  nonneg := sq_nonneg _
  error := by
    intro g hg
    let r := D.flightRoot * √(volume.real D.selection.labels)
    have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hs : shellDistance D.time ^ 2 ≤ 50000 * r ^ 2 := by
      refine (radialFactor_bound D.time_pos).trans_eq ?_
      unfold r
      rw [mul_pow, D.flightRoot_sq,
        Real.sq_sqrt D.volume_pos.le, D.volume_share]
      have := D.share_pos
      have := D.time_pos
      field_simp
      ring
    refine (local_settling hr hs hg).trans_eq ?_
    rw [← D.preparation, show r = D.flightRoot * √(volume.real D.selection.labels) from rfl,
      ← add_mul, mul_pow, Real.sq_sqrt D.volume_pos.le]

/-- At full coverage neither term depends on a turn index. -/
theorem rapid_at_full (hu : D.share = 1) (ht : 1000 ≤ D.time) :
    D.rapid.cost = (√(33280000000000 / D.time ^ 7) + √(2 / 10 ^ 10)) ^ 2 := by
  simp only [rapid, flightRoot, inputRoot, radialFactor, ht, ↓reduceIte, hu, mul_one]

/-- A single strip at partial coverage pays at least the cube of the
share times the root error of a full strip of the same phase width.
The comparison allows the smaller coefficient even for early flights. -/
theorem rapid_lower (hr : D.radius = 0) :
    D.share ^ 3 * (√(33280000000000 / (320000 * D.width) ^ 7) + √(2 / 10 ^ 10)) ≤
      √D.rapid.cost := by
  have hu := D.share_pos
  have ht := D.time_pos
  have hw := D.positive
  have hf : 0 ≤ D.flightRoot := Real.sqrt_nonneg _
  have hi : 0 ≤ D.inputRoot := Real.sqrt_nonneg _
  have he : 320000 * D.width = D.time * D.share := by
    rw [share, hr, mul_div_cancel₀ _ ht.ne']
    simp
  rw [rapid, Real.sqrt_sq (add_nonneg hf hi), mul_add, he]
  apply add_le_add
  · apply le_of_sq_le_sq _ hf
    rw [mul_pow, Real.sq_sqrt (by positivity), D.flightRoot_sq]
    field_simp
    exact radialFactor_lower _
  · apply le_of_sq_le_sq _ hi
    rw [mul_pow, Real.sq_sqrt (by norm_num), inputRoot, Real.sq_sqrt (by positivity)]
    field_simp
    exact pow_le_one₀ hu.le D.share_le

end
end PhyslibColdAtoms.Scattering.StripDesign
