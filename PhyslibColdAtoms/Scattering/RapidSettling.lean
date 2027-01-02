/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ContourShift
import PhyslibColdAtoms.Scattering.RapidDistance
import PhyslibColdAtoms.Scattering.ShellRays

/-!
# The squared flight error decays as the inverse seventh power

## Overview

The shell profile vanishes cubically at each end of its band.
Shifting the integral into the lower half-plane makes the dependence
on these two zeros explicit. Each vertical side contributes a third
moment of a decaying exponential. This gives four inverse powers of
the phase gradient for the amplitude. Squaring and integrating over
the radius leaves seven inverse powers of flight time.

## Key results

* `shell_remainder_bound` controls the oscillatory integral at every
  positive radius from time 200.
* `shellDistance_seventh` bounds the squared error at any positive time.
* `shellDistance_seventh_late` improves the coefficient to 8.32 × 10⁹
  from time 1000. At that time the squared error is at most 8.32 × 10⁻¹².

## Hypotheses

The nominal spherically symmetric shell has wave numbers from 1/8 to
3/8 and the specified cubic profile. Both masses and the hard-sphere
radius are one, with ℏ = 1. An arbitrary perturbation of the initial
state requires an additional preparation allowance.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
noncomputable section

/-- Each end of the band contributes an inverse fourth power. -/
theorem shell_remainder_bound {t : ℝ} (ht : 200 ≤ t) (r : ℝ) (hr : 0 < r) :
    ‖∫ k in (1 / 8 : ℝ)..3 / 8, reversePhase (max 2 (1 + r)) t k *
      ((beamBase k * Real.sin (k * min 1 r) : ℝ) : ℂ)‖ ≤
    384 / (t / 4 + r - 28) ^ 4 + 3456 / (3 * t / 4 + r - 18) ^ 4 := by
  have hs : 1 + r ≤ max 2 (1 + r) := le_max_right _ _
  have hm : min 1 r ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one hr.le, min_le_left _ _⟩
  have hl (y : ℝ) (hy : 0 ≤ y) := shellRay_left (t := t) hs hm y hy
  have hu (y : ℝ) (hy : 0 ≤ y) := shellRay_right (t := t) hs hm y hy
  have h := band_contour_le (shellRay_diff (max 2 (1 + r)) t (min 1 r))
    (a := 1 / 8) (b := 3 / 8) (A := 64) (B := 576)
    (p := t / 4 + r - 28) (q := 3 * t / 4 + r - 18)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by intros y hy; push_cast; exact hl y hy)
    (by intros y hy; push_cast; exact hu y hy)
    (shellRay_bottom hs hm ht hr.le)
  simpa only [shellRay_real, show (6 : ℝ) * 64 = 384 by norm_num,
    show (6 : ℝ) * 576 = 3456 by norm_num] using h

/-- Across all positive times, splice the two-endpoint estimate to the
inverse-cubic estimate at time 200. -/
theorem shellDistance_seventh {t : ℝ} (ht : 0 < t) :
    shellDistance t ^ 2 ≤ 1280000000000 / t ^ 7 := by
  rcases le_total 200 t with h | h
  · exact (shellDistance_endpoint h (shell_remainder_bound h)).1
  refine (shellDistance_sq_cubic ht).trans ?_
  field_simp
  linarith only [pow_le_pow_left₀ ht.le h 4]

/-- The smaller coefficient uses both endpoint gradients at times
from 1000 onwards. -/
theorem shellDistance_seventh_late {t : ℝ} (ht : 1000 ≤ t) :
    shellDistance t ^ 2 ≤ 8320000000 / t ^ 7 := by
  have h : 200 ≤ t := le_trans (by norm_num) ht
  exact (shellDistance_endpoint h (shell_remainder_bound h)).2 ht

end

end PhyslibColdAtoms.Scattering
