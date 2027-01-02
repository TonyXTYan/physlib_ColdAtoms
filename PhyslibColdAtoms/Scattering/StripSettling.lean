/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ShellLocalisation
import PhyslibColdAtoms.Scattering.StripLimits

/-!
# A flight error bound per unit strip volume

## Overview

The global squared settling error of the radial shell is at most
800/t³ for every positive time. Only one fifty-thousandth of this allowance is
needed in the slab covering both input branches. The preparation
error may concentrate there, so we include it in full.

For residual phase half-width h and volume share u, flight time is
at least 320000 h/u. Expressing the cost per unit first-input volume
in these two variables makes it applicable at short and long times.

## Key results

* `shellDistance_sq_cubic` bounds the global squared flight error for
  every positive time.
* `StripDesign.flightCost` separates flight and preparation costs.
* `StripDesign.slab_error` bounds the local squared discrepancy relative
  to first-input volume.
* `StripDesign.Allowance` pairs a cost with its uniform error proof.

## Hypotheses

The hard sphere has unit radius, the relative kinetic coefficient is
one and the input lies within 10⁻⁹ in L² of the specified radial shell.
Only the nominal shell is required to be rotationally invariant.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory
noncomputable section

/-- Rounding the coefficient of the inverse cube upwards gives a
bound valid even before the large-time regime. -/
theorem shellDistance_sq_cubic {t : ℝ} (ht : 0 < t) :
    shellDistance t ^ 2 ≤ 800 / t ^ 3 := by
  refine (shellDistance_sq_le ht).trans ?_
  field_simp
  linarith only [ht, pow_pos ht 2, pow_pos ht 3, pow_pos ht 4]

namespace StripDesign

/-- Local squared error per unit nominal first-input volume. The first
term bounds the flight contribution, the second the preparation error. -/
def flightCost (h u : ℝ) : ℝ :=
  (1 / 10 ^ 10) * u ^ 2 / h ^ 3 + (102 / 10 ^ 10) / u

variable (D : StripDesign)

private lemma cost_le :
    1.02 * (0.016 / D.time ^ 3) + 51 / 10 ^ 18 ≤
      flightCost D.width D.share * volume.real D.selection.labels := by
  have ht := D.time_pos
  have hw := D.positive
  have hu := D.share_pos
  have h : 320000 * D.width ≤ D.share * D.time := by
    rw [share, div_mul_cancel₀ _ ht.ne']
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  rw [D.volume_share, flightCost, add_mul]
  apply add_le_add
  · field_simp
    linarith only [pow_le_pow_left₀ (by positivity) h 3, pow_pos hw 3]
  · field_simp
    norm_num

/-- The whole slab, including the two branches of the moving filters,
uses at most the flight cost times the nominal first-input volume. -/
theorem slab_error {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    (∫ k in shearSlab, ‖sphereMeasurement D.time g k - shellReference D.time k‖ ^ 2) ≤
      flightCost D.width D.share * volume.real D.selection.labels := by
  let r := √(0.016 / D.time ^ 3)
  have ht := D.time_pos
  have hr : r ^ 2 = 0.016 / D.time ^ 3 := Real.sq_sqrt (by positivity)
  have hs : shellDistance D.time ^ 2 ≤ 50000 * r ^ 2 := by
    rw [hr]
    refine (shellDistance_sq_cubic ht).trans_eq ?_
    ring
  refine (local_settling (r := r) (Real.sqrt_nonneg _) hs hg).trans (le_trans ?_ D.cost_le)
  linarith only [hr, sq_nonneg (r - 50 / 1000000000)]

/-- An error allowance per unit nominal volume, uniform in every permitted
preparation. Packaging the estimate with the cost ensures that optimisation
and the physical prediction always use the same hypothesis. -/
structure Allowance (D : StripDesign) where
  /-- Nonnegative upper bound on the squared discrepancy per unit volume. -/
  cost : ℝ
  /-- The root discrepancy is real and nonnegative. -/
  nonneg : 0 ≤ cost
  /-- Local estimate for the full perturbed wave on the two input bands. -/
  error : ∀ {g : SquareIntegrable}, ‖g - shellInput‖ ≤ 1 / 1000000000 →
    (∫ k in shearSlab, ‖sphereMeasurement D.time g k - shellReference D.time k‖ ^ 2) ≤
      cost * volume.real D.selection.labels

/-- The inverse-cubic estimate gives the original local error allowance. -/
def cubic : D.Allowance where
  cost := flightCost D.width D.share
  nonneg := by
    have := D.positive
    have := D.share_pos
    unfold flightCost
    positivity
  error := D.slab_error

end StripDesign

end

end PhyslibColdAtoms.Scattering
