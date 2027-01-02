/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignGains
import PhyslibColdAtoms.Scattering.MomentumSource

/-!
# A uniform moving source for every strip design

## Overview

Use the whole box of allowed half total momenta. The two transverse
tolerances are fixed. The allowed difference of the first two total
momentum components scales as the phase half-width divided by flight
time. The uniform source has nonzero variance even in that narrow
direction. The probability of the original box can be read directly
from the ratio of the two shear bounds.

## Key results

* `StripDesign.allowed_iff_total` expresses the tolerance in total momentum.
* `StripDesign.source_allowed` supplies the almost-sure support condition.
* `StripDesign.source_mean` and `StripDesign.source_variance` show that
  the source is centred and has three-dimensional spread.
* `StripDesign.source_boostBox` measures the part of the enlarged source
  inside the original box.
* `StripDesign.baseline_source` recovers the original moving source exactly.

## Hypotheses

These statements describe a uniform classical mixture of equal-mass
pairs. The support and moment calculations concern the centre-of-mass
motion. They impose no production rate and make no assumptions about
measurement outcomes.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set ProbabilityTheory
noncomputable section

variable (D : StripDesign) {s : Space3}

/-- The physical total momentum P = 2s obeys symmetric bounds in
the three sheared coordinates. -/
theorem allowed_iff_total :
    D.Allowed s ↔
      |((2 : ℝ) • s) 0 - ((2 : ℝ) • s) 1| ≤ D.tolerance ∧
      |((2 : ℝ) • s) 1| ≤ 2 / 10 ^ 5 ∧ |((2 : ℝ) • s) 2| ≤ 2 / 10 ^ 5 := by
  simp only [tolerance, PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show 0.004 * D.width / D.time = 2 * (0.002 * D.width / D.time) by ring]
  constructor
  · rintro ⟨ha, hb, hc⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The box used to draw a half total momentum is exactly the set
required by the local-filter overlap argument. -/
theorem allowed_iff_mem :
    D.Allowed s ↔ s ∈ momentumBox (0.002 * D.width / D.time) := by
  rw [mem_momentumBox]
  exact ⟨fun h => ⟨h.shear, h.second, h.third⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The admissible source volume relative to that of the original box. -/
theorem allowed_volume :
    volume.real {s | D.Allowed s} =
      (10 ^ 11 * D.width / D.time) * volume.real boostBox := by
  have he : {s | D.Allowed s} = momentumBox (0.002 * D.width / D.time) :=
    Set.ext fun _ => D.allowed_iff_mem
  rw [he, momentumBox_volume D.shear_pos.le, boostBox_eq, momentumBox_volume (by norm_num)]
  ring

/-- Uniform law on the full admissible box of half total momenta. -/
def source : Measure Space3 := uniformBox (0.002 * D.width / D.time)

/-- Every design gives a positive finite box, so its source has unit mass. -/
instance : IsProbabilityMeasure D.source := uniformBox_probability D.shear_pos

/-- The source meets the local-filter bounds almost surely. -/
theorem source_allowed : ∀ᵐ s ∂D.source, D.Allowed s := by
  simp only [source, D.allowed_iff_mem]
  exact uniformBox_mem _

/-- The actual total momentum is centred in every direction. -/
theorem source_mean (v : Space3) : (∫ s, totalComponent v s ∂D.source) = 0 :=
  uniformBox_mean _ _

/-- The actual total momentum has nonzero variance in every nonzero
direction, including the direction of the kick. -/
theorem source_variance {v : Space3} (hv : v ≠ 0) :
    0 < variance (totalComponent v) D.source :=
  uniformBox_variance D.shear_pos D.shear_le hv

/-- For a design containing the original box, its uniform source assigns
that box exactly the reciprocal of the volume gain. -/
theorem source_boostBox (h : 2 / 10 ^ 14 ≤ 0.002 * D.width / D.time) :
    D.source.real boostBox = D.time / (10 ^ 11 * D.width) := by
  rw [source, boostBox_eq, uniformBox_inner (by norm_num) h]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The original 901 strips have enough label volume for the same
absolute perturbation allowance as the optimised family. -/
theorem baseline_eligible : baseline.Eligible := by
  rw [eligible_iff]
  norm_num [baseline]

/-- At the baseline the enlarged family gives precisely the original
uniform law of half total momenta. -/
theorem baseline_source : baseline.source = boxSource := by
  have he : 0.002 * baseline.width / baseline.time = 2 / 10 ^ 14 := by
    norm_num [baseline]
  rw [source, he, boxSource, boostBox_eq, uniformBox]

end

end PhyslibColdAtoms.Scattering.StripDesign
