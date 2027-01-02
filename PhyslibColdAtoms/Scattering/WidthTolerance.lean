/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.RapidWindow

/-!
# A fixed strip with a width tolerance

## Overview

At least 96% coverage forces exactly one strip. Its physical shear
width is between 0.000012 and 0.0000125. The allowed shear in total
momentum scales with that width. A common source box works over the
whole range. Writing the phase half-width as a function of the flight
time leaves both the physical selection and the box unchanged.

## Key results

* `StripDesign.wide_geometry` gives the strip count, physical width
  and shear allowance in terms of coverage.
* `StripDesign.wide_allowed` gives a common source box.
* `StripDesign.retime_filter` keeps that selection and the source
  fixed over the entire interval.
* `StripDesign.wide_budget` gives uniform weight estimates for
  each allowed shift and time.

## Hypotheses

One centred strip, time from 1000 to 2000, fixed physical width
covering at least 96% of the detuning interval and the transverse
widths 0.02. Unit sphere and masses, ℏ = 1 and relative input within
10⁻⁹ in L² of the correlated shell. Keep all of the initial error.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

variable (D : StripDesign) (hu : 0.96 ≤ D.share) {t : ℝ} (ht : t ∈ Icc 1000 2000)

include hu in
/-- A wide design has just one strip. Both its physical width and the
allowable shear in total momentum scale linearly with coverage. -/
theorem wide_geometry : D.radius = 0 ∧ 4 * D.width / D.time = D.share / 80000 ∧
    D.tolerance = D.share / 80000000 := by
  have hr : D.radius = 0 := by
    by_contra h
    linarith only [D.share_multi h, hu]
  refine ⟨hr, ?_, ?_⟩ <;> simp only [share, hr, Nat.cast_zero, tolerance] <;> ring

include hu in
/-- Sufficient bounds on the total momentum, common to all widths
from 96% up to full coverage. -/
theorem wide_allowed {s : Space3}
    (hx : |((2 : ℝ) • s) 0 - ((2 : ℝ) • s) 1| ≤ 0.000000012)
    (hy : |((2 : ℝ) • s) 1| ≤ 2 / 10 ^ 5) (hz : |((2 : ℝ) • s) 2| ≤ 2 / 10 ^ 5) :
    D.Allowed s := by
  apply D.allowed_iff_total.mpr
  rw [(D.wide_geometry hu).2.2]
  exact ⟨by linarith only [hu, hx], hy, hz⟩

/-- The one-strip design with the same coverage at a given time. -/
def retime : StripDesign where
  time := t
  width := t * D.share / 320000
  radius := 0
  positive := by
    have hp : 0 < t := by linarith only [ht.1]
    exact div_pos (mul_pos hp D.share_pos) (by norm_num)
  narrow := by
    have : 0 ≤ t := by linarith only [ht.1]
    linarith only [ht.2, mul_le_mul_of_nonneg_left D.share_le this]
  fits := by
    have : 0 ≤ t := by linarith only [ht.1]
    rw [Nat.cast_zero, mul_zero, zero_add]
    linarith only [mul_le_mul_of_nonneg_left D.share_le this]

/-- The change of time preserves the first-input volume. -/
lemma retime_share : (D.retime ht).share = D.share := by
  have : 0 < t := by linarith only [ht.1]
  change 320000 * (t * D.share / 320000) * (2 * ((0 : ℕ) : ℝ) + 1) / t = _
  push_cast
  field_simp
  ring

include hu in
/-- Retiming a wide filter changes neither the physical selection nor
the set of admissible source shifts. -/
theorem retime_filter : (D.retime ht).selection = D.selection ∧
    ∀ s, (D.retime ht).Allowed s ↔ D.Allowed s := by
  have hu' : 0.96 ≤ (D.retime ht).share := by rwa [retime_share]
  obtain ⟨hr, hw, hx⟩ := D.wide_geometry hu
  obtain ⟨hr', hw', hx'⟩ := (D.retime ht).wide_geometry hu'
  rw [retime_share] at hw' hx'
  have he : 2 * (D.retime ht).width / (D.retime ht).time = 2 * D.width / D.time := by
    ring_nf at hw hw' ⊢
    linarith only [hw, hw']
  constructor
  · rw [selection, selection, KickSelection.mk.injEq]
    simp [turns, hr, hr', strip, he]
  · intro s
    rw [allowed_iff_total, allowed_iff_total, hx, hx']

include hu ht in
/-- Each admissible shift has a uniform error budget through the time
interval. The joint fraction floor scales with the physical width. -/
theorem wide_budget {s : Space3} (hs : D.Allowed s) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    D.selection.Budget s (sphereMeasurement t g) (0.000000140359 * D.share)
      0.0000083 0.00631 := by
  have hu' : 0.96 ≤ (D.retime ht).share := by rwa [retime_share]
  let E := (D.retime ht).wideEstimate ht hu'
  have h := E.budget (((D.retime_filter hu ht).2 s).mpr hs) hg
  have hf : 0.000000140359 * D.share ≤ E.fraction := by
    simp only [Tuned.fraction, E, wideEstimate, retime_share]
    ring_nf
    linarith only [D.share_pos]
  rw [(D.retime_filter hu ht).1] at h
  exact ⟨h.positive, (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans h.passed,
    h.defect, h.single⟩

end
end PhyslibColdAtoms.Scattering.StripDesign
