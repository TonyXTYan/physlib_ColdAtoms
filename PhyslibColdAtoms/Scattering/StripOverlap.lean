/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignOverlap

/-!
# Retained volume under opposite momentum shifts

## Overview

At time 10⁹ with phase half-width 0.01, the general strip geometry
recovers the original one-strip and 901-strip filters. In both cases
the same bound on half total momentum permits the local shifts. Each
contracted strip passes both tests and distinct turns remain separate.

## Key results

* `StripDesign.baseline_selection` identifies the 901-strip design with
  the original filter, including the boundaries of the strips.
* `KickSelection.central_overlap` gives the joint volume and transverse
  bounds for a single pair of windows.
* `KickSelection.strips_overlap` gives the same fractional tolerance
  for all 901 strips together.

## Hypotheses

The two unit masses have half total momentum satisfying `SmallBoost`.
The filter centres are fixed in the laboratory. The shifts are used
only to describe which relative momenta these filters admit.
-/

namespace PhyslibColdAtoms.Scattering

open Set
noncomputable section

variable {s : Space3}

namespace StripDesign

/-- The original 901 strips at time 10⁹ with residual phase at most
0.01 radians. -/
def baseline : StripDesign where
  time := 1000000000
  width := 0.01
  radius := 450
  positive := by norm_num
  narrow := by norm_num
  fits := by norm_num; linarith only [Real.pi_lt_d4]

private lemma fixed_strip (D : StripDesign) (ht : D.time = 1000000000)
    (hw : D.width = 0.01) (m : ℤ) : D.strip m = phaseStrip m := by
  ext k
  rw [D.mem_strip, mem_phaseStrip, ht, hw]

private lemma fixed_allowed (D : StripDesign) (ht : D.time = 1000000000)
    (hw : D.width = 0.01) : D.Allowed s ↔ SmallBoost s := by
  have he : 0.002 * D.width / D.time = 2 / 10 ^ 14 := by rw [ht, hw]; norm_num
  exact ⟨fun h => ⟨he ▸ h.shear, h.second, h.third⟩,
    fun h => ⟨he.symm ▸ h.shear, h.second, h.third⟩⟩

/-- The original sheared momentum condition is recovered exactly. -/
theorem baseline_allowed_iff : baseline.Allowed s ↔ SmallBoost s :=
  fixed_allowed baseline rfl rfl

/-- The filter is precisely the earlier 901-strip selection. -/
theorem baseline_selection : baseline.selection = KickSelection.strips := by
  rw [selection, KickSelection.strips, KickSelection.mk.injEq]
  simp only [fixed_strip baseline rfl rfl]
  norm_num [turns, baseline, phaseWindow]

private def single : StripDesign :=
  { baseline with radius := 0, fits := by norm_num [baseline] }

private lemma single_selection : single.selection = KickSelection.central := by
  rw [selection, KickSelection.central, KickSelection.mk.injEq]
  simp only [fixed_strip single rfl rfl]
  norm_num [turns, single, baseline, phaseStrip_zero]

end StripDesign

namespace KickSelection

open StripDesign

/-- The original two windows retain a jointly accepted inner box. -/
theorem central_overlap (hs : SmallBoost s) : central.Overlap s := by
  rw [← single_selection]
  exact single.overlap ((fixed_allowed single rfl rfl).mpr hs)

/-- All 901 strips retain the same fractional overlap. No ladder can
straddle two distinct turns, even when only its boundary is shared. -/
theorem strips_overlap (hs : SmallBoost s) : strips.Overlap s := by
  rw [← baseline_selection]
  exact baseline.overlap (baseline_allowed_iff.mpr hs)

end KickSelection

end

end PhyslibColdAtoms.Scattering
