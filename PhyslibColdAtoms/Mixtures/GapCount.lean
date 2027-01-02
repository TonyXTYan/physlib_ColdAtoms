/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactModes
import PhyslibColdAtoms.Scattering.EnergyShell

/-!
# Counting transfers in an energy interval

## Overview

For free kinetic energies, a transfer changes the relative energy by
ħ²/(2μ) times the change in the squared length of the relative wave
vector. A bound on the number of lattice sites in a spherical shell
therefore controls the number of transfers with energy gap within r
of any chosen energy y.

For a fixed final wave number bound B the estimate grows linearly
with r, plus a term due to the variation across each lattice cell.
It is uniform in the centre of the interval and in the incident state.

## Key results

* `transferGap_count_le` gives the count for any finite set of transfers.

## Hypotheses

The reduced mass μ and spacing h are positive. The half-width r may
be zero. Each final relative wave number is at most B, with h ≤ B.
No separation of the energy levels is assumed.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Real Scattering
open Bogoliubov (kinetic)

/-- **Number of transfers with energy gap within r of y.** The leading
term is proportional to the volume and to r. The second term counts
the possible loss in resolution from the spacing h. -/
theorem transferGap_count_le {μ h B r : ℝ} {K : Space3} {A : Finset (Fin 3 → ℤ)}
    (hμ : 0 < μ) (hh : 0 < h) (hB : h ≤ B) (hr : 0 ≤ r)
    (hK : ∀ q ∈ A, ‖K + point h q‖ ≤ B) (y : ℝ) :
    ((A.filter fun q => |y - transferGap μ K h q| ≤ r).card : ℝ) ≤
      (8 * π * B * (2 * μ / ℏ ^ 2) / h ^ 3) * r + 24 * π * B ^ 2 / h ^ 2 := by
  have := ℏ_pos
  let c := 2 * μ / ℏ ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hs : h ^ 3 * ((A.filter fun q => |y - transferGap μ K h q| ≤ r).card : ℝ) ≤
      8 * π * B * (c * r + 3 * h * B) := by
    refine energyShell_volume_le (K := K) (y := ‖K‖ ^ 2 + c * y) hh hB (mul_nonneg hc.le hr)
      (fun q hq => hK q (Finset.mem_filter.mp hq).1) ?_
    intro q hq
    have he : ‖K + point h q‖ ^ 2 - (‖K‖ ^ 2 + c * y) =
        -(c * (y - transferGap μ K h q)) := by
      unfold c transferGap kinetic
      field_simp
      ring
    rw [he, abs_neg, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hq).2 hc.le
  refine (le_div_iff₀' (pow_pos hh 3) |>.mpr hs).trans_eq ?_
  unfold c
  field_simp
  ring

end PhyslibColdAtoms.Mixtures.Contact
