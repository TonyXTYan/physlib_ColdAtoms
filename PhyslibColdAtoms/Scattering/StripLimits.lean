/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignGains
import PhyslibColdAtoms.Scattering.DesignOverlap
import PhyslibColdAtoms.Scattering.StripRotations

/-!
# Geometric limits without a lower bound on flight time

## Overview

Measure the occupied volume relative to one strip filling the entire
detuning interval. Every allowed design occupies at most that volume.
Adding side strips reduces the possible share to at most 15%. The
largest absolute tolerance for total momentum and the greatest possible
share occur at the same edge of the single-strip family.

The nominal labels and both of the shifted laboratory selections, each
including its translated partner, stay in a common slab with 50,000
disjoint isometric images. This permits one estimate of the radial
flight error on all of the relevant inputs.

## Key results

* `StripDesign.volume_share` relates the share to the first-input volume.
* `StripDesign.share_multi` bounds the share for any nonzero turn radius.
* `StripDesign.share_eq_iff` and `StripDesign.tolerance_eq_iff` identify
  equality at the detuning edge of one strip.
* `StripDesign.slab` and `StripDesign.slab_nominal` enclose both rungs.

## Hypotheses

All selected turns lie in the pulse detuning interval and the residual
phase half-width is positive and at most 0.3 radians. The local shifts
obey the design's half total momentum bounds. No lower time cut beyond
the detuning condition is imposed here.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

variable (D : StripDesign) {k s : Space3}

/-- Fraction occupied by the first-input strips in the entire detuning
interval, with transverse widths held fixed. -/
def share : ℝ := 320000 * D.width * (2 * (D.radius : ℝ) + 1) / D.time

/-- The full first-input detuning interval has volume 5 × 10⁻⁹. -/
theorem volume_share : volume.real D.selection.labels = (5 / 10 ^ 9) * D.share := by
  rw [D.volume_eq, share]
  ring

/-- A positive phase width gives a positive share even for one strip. -/
theorem share_pos : 0 < D.share := by
  have ht := D.time_pos
  have hw := D.positive
  unfold share
  positivity

/-- If any side strips are admitted, gaps between turns keep at least
85% of the full detuning interval empty. -/
theorem share_multi (hr : D.radius ≠ 0) : D.share ≤ 0.15 := by
  have hr' : (1 : ℝ) ≤ D.radius := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg D.radius)
  have hw := mul_le_mul_of_nonneg_right D.narrow (Nat.cast_nonneg D.radius)
  rw [share, div_le_iff₀ D.time_pos]
  linarith only [D.fits, hπ, hw, hr', D.narrow, D.positive]

/-- No design exceeds the full first-input volume. -/
theorem share_le : D.share ≤ 1 := by
  by_cases hr : D.radius = 0
  · rw [share, hr, Nat.cast_zero, div_le_iff₀ D.time_pos]
    linarith only [D.width_le]
  · exact (D.share_multi hr).trans (by norm_num)

/-- Full coverage requires and suffices for a single strip whose edge
reaches the detuning limit. -/
theorem share_eq_iff : D.share = 1 ↔ D.radius = 0 ∧ D.time = 320000 * D.width := by
  constructor
  · intro he
    have hr : D.radius = 0 := by
      by_contra h
      linarith only [D.share_multi h, he]
    rw [share, hr, Nat.cast_zero, div_eq_iff D.time_pos.ne'] at he
    exact ⟨hr, by linarith only [he]⟩
  · rintro ⟨hr, ht⟩
    rw [share, hr, Nat.cast_zero, div_eq_iff D.time_pos.ne']
    linarith only [ht]

/-- The shear of the total momentum cannot be allowed more than
1.25 × 10⁻⁸ within this family of local filters. -/
theorem tolerance_cap : D.tolerance ≤ 1 / 80000000 := by
  rw [tolerance, div_le_iff₀ D.time_pos]
  linarith only [D.width_le]

/-- The widest total momentum tolerance is attained precisely by
the single strips filling the detuning interval. -/
theorem tolerance_eq_iff :
    D.tolerance = 1 / 80000000 ↔ D.radius = 0 ∧ D.time = 320000 * D.width := by
  rw [tolerance, div_eq_iff D.time_pos.ne']
  constructor
  · intro he
    have hr : D.radius = 0 := by
      by_contra h
      have hp : 0 < 2 * Real.pi * (D.radius : ℝ) := by positivity
      linarith only [he, D.fits, hp]
    exact ⟨hr, by linarith only [he]⟩
  · rintro ⟨_, ht⟩
    linarith only [ht]

-- The kick preserves the sum and lowers the difference by one half.
private lemma shifted (hs : D.Allowed s) (hk : k + s ∈ D.selection.labels) :
    k ∈ shearSlab ∧ k + kickQ ∈ shearSlab := by
  have hd := D.energy hk
  obtain ⟨_, _, _, hy, _⟩ := D.mem_iff.mp hk
  simp only [kickQ_energy_diff, PiLp.add_apply, abs_le] at hd hy
  have h₁ : |s 0 - s 1| ≤ 0.00000000625 := by
    refine hs.shear.trans ?_
    rw [div_le_iff₀ D.time_pos]
    linarith only [D.width_le]
  have h₂ := abs_le.mp hs.second
  have hx : |k 0 - k 1 - 1 / 4| ≤ 0.0000063 := by
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith only [h₁, hd]
  have hsum : 0.229 ≤ k 0 + k 1 ∧ k 0 + k 1 ≤ 0.271 := by
    constructor <;> linarith only [abs_le.mp hx, hy, h₂]
  have hs' : (k + kickQ) 0 + (k + kickQ) 1 = k 0 + k 1 := by
    norm_num [kickQ, haloAxis, PiLp.single_apply]
    ring
  have hd' : (k + kickQ) 0 - (k + kickQ) 1 = k 0 - k 1 - 1 / 2 := by
    norm_num [kickQ, haloAxis, PiLp.single_apply]
    ring
  constructor
  · refine ⟨?_, hsum⟩
    rw [abs_of_nonneg (by linarith only [abs_le.mp hx] : 0 ≤ k 0 - k 1)]
    exact hx
  · rw [shearSlab, mem_ofPred_eq, hs', hd',
      abs_of_nonpos (by linarith only [abs_le.mp hx] : k 0 - k 1 - 1 / 2 ≤ 0)]
    refine ⟨?_, hsum⟩
    rw [abs_le] at hx ⊢
    constructor <;> linarith only [hx]

/-- Both input rungs admitted by at least one station lie in the
same pair of bands, uniformly over the allowed momentum shifts. -/
theorem slab (hs : D.Allowed s) : pairedRegion (D.selection.eitherSide s) ⊆ shearSlab := by
  have h {k : Space3} (hk : k ∈ D.selection.eitherSide s) :
      k ∈ shearSlab ∧ k + kickQ ∈ shearSlab :=
    hk.elim (fun hp => D.shifted hs hp) (fun hm => D.shifted hs.neg hm)
  rintro k (hk | ⟨l, hl, rfl⟩)
  · exact (h hk).1
  · exact (h hl).2

/-- Both nominal input rungs satisfy the same enclosure. -/
theorem slab_nominal : pairedRegion D.selection.labels ⊆ shearSlab := by
  simpa [KickSelection.eitherSide, KickSelection.localLabels] using D.slab D.allowed_zero

end

end PhyslibColdAtoms.Scattering.StripDesign
