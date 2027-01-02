/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PhaseStrips
import PhyslibColdAtoms.Scattering.TranslatedWeight

/-!
# Post-collision weight and mismatch across 901 phase strips

## Overview

Each first input lies on a strip with its own integer turn of the free
phase. Removing that turn leaves at most 0.01 radians. The radial change
also affects the shell profile and the hard-sphere phase. A uniform
bound on the difference of reference amplitudes and a single global
squared error estimate control the actual finite-time packet.

## Key results

* `phaseWindow_reference` bounds the complex amplitude difference on
  every strip for the outgoing reference.
* `phaseWindow_pair` bounds both the admitted weight and the integrated
  squared amplitude mismatch for the measured packet.
* `phaseWindow_admission` gives the admitted fraction before detection,
  with the full packet weight in the denominator.

## Hypotheses

The hard sphere has radius one. The free kinetic coefficient is one
and the flight time is fixed at 10⁹. The input may differ from the
correlated shell by 10⁻⁹ in absolute L² norm without any symmetry
requirement on that error. For opposite local windows the total
momentum is zero. An admitted fraction alone gives no detector score.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory

/-- Each turn gives the same reference bound, including the change of
scattering phase and the variation in the shell profile. -/
theorem phaseWindow_reference {k : Space3} (hk : k ∈ phaseWindow) :
    ‖shellReference 1000000000 k - shellReference 1000000000 (k + kickQ)‖ ≤ 0.0101 := by
  obtain ⟨m, _, hm⟩ := mem_phaseWindow.mp hk
  exact translated_reference_mod (phaseWindow_subset hk) (phaseWindow_energy hk)
    (m := m) (mem_phaseStrip.mp hm).1

/-- The two post-collision input weights sum to at least 1.93 × 10⁻¹¹.
The integrated squared mismatch is at most one ten-thousandth of this
combined weight. Both quantities are unnormalised. -/
theorem phaseWindow_pair {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement 1000000000 g
    193 / 10 ^ 13 ≤ pairedWeight phaseWindow x ∧
      (∫ k in phaseWindow, kickDefect x k) ≤ 0.0001 * pairedWeight phaseWindow x ∧
      ‖x‖ ^ 2 ≤ 0.07 := by
  obtain ⟨hw, hd⟩ := translated_pair_bounds measurableSet_phaseWindow phaseWindow_subset
    (t := 1000000000) (by norm_num) hg (fun _ hk => phaseWindow_reference hk)
  rw [phaseWindow_volume, kickWindow_volume] at hw hd
  exact ⟨by linarith only [hw], by linarith only [hw, hd], sphereMeasurement_weight_le _ hg⟩

/-- A strictly positive full weight and a lower bound on the probability
of admission by the two windows, with every incident pair counted. -/
theorem phaseWindow_admission {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let x := sphereMeasurement 1000000000 g
    0 < ‖x‖ ^ 2 ∧ 275 / 10 ^ 12 < pairedWeight phaseWindow x / ‖x‖ ^ 2 ∧
      pairedWeight phaseWindow x / ‖x‖ ^ 2 ≤ 1 := by
  let x := sphereMeasurement 1000000000 g
  obtain ⟨hw, _, hn⟩ := phaseWindow_pair hg
  have hle : pairedWeight phaseWindow x ≤ ‖x‖ ^ 2 := by
    rw [pairedWeight_union measurableSet_phaseWindow phaseWindow_subset, norm_sq_eq_integral]
    exact setIntegral_le_integral ((Lp.memLp x).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ => sq_nonneg _)
  have hx : 0 < ‖x‖ ^ 2 := by linarith only [hw, hle]
  refine ⟨hx, (lt_div_iff₀ hx).2 ?_, (div_le_one hx).2 hle⟩
  linarith only [hw, hn]

end PhyslibColdAtoms.Scattering
