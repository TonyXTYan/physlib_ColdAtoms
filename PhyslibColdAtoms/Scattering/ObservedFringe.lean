/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SectorFringe
import PhyslibColdAtoms.Scattering.MixedBell

/-!
# One phase shift for the whole source

## Overview

Average the detector tables at fixed settings, across all incident
pairs and all total momenta. The resulting correlation has just one
complex coefficient. It is the average of the sector coefficients,
whose phases may cancel. A single common shift at Bob's station
attains the largest signed CHSH value even when the coefficient vanishes.

## Key results

* `KickSelection.observed_eq` and `KickSelection.observed_recover`
  give the fringe and recover its coefficients from three correlations.
* `KickSelection.observed_fixed` gives the score for the original four
  phases without any adjustment. `KickSelection.observed_preset_recover`
  uses three of those same four correlations.
* `KickSelection.observed_le` bounds every four-phase choice.
  `KickSelection.observed_max` and `KickSelection.observed_violation_iff`
  give the attainable maximum and its exact violation criterion.

## Hypotheses

A setting-independent classical distribution of half total momenta,
common relative packet of positive weight, fixed local filters with
the stated overlap geometry, fixed drive and calibration offset on
each arm and independent 85% detection. Phase selection is common to
the entire source. The three correlations are population values.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory PhyslibQuantumMechanics
noncomputable section

variable (S : KickSelection) (p q : KickSetting 0) (x : SquareIntegrable)
  (ν : Measure Space3)

/-- Correlation on all nine observed cells at each pair of scan angles. -/
def observed (a b : ℝ) : ℝ :=
  clickProduct (S.mixedTable x (p.scan a) (q.scan b) ν)

/-- Mean constant term, including unpaired admissions and all rejections. -/
def observedBackground : ℝ := ∫ s, S.sectorBackground s p q x ∂ν

/-- Average the complex amplitudes of the fringes, preserving their signs and phases. -/
def observedCoefficient : ℂ := ∫ s, S.sectorCoefficient s p q x ∂ν

/-- Concentration at total momentum zero gives the stationary table at every phase. -/
theorem observed_zero (a b : ℝ) :
    S.observed p q x (Measure.dirac 0) a b =
      clickProduct (S.table (p.scan a) (q.scan b) x) := by
  rw [observed, mixed_zero]

variable [IsProbabilityMeasure ν] (ho : ∀ᵐ s ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
include ho hx

/-- Both integrals exist under the same hypotheses as the observed detector law. -/
lemma integrable_sector_coefficients :
    Integrable (fun s => S.sectorBackground s p q x) ν ∧
      Integrable (fun s => S.sectorCoefficient s p q x) ν := by
  have hi (a b : ℝ) : Integrable (fun s =>
      Bell.fringe (S.sectorBackground s p q x) (S.sectorCoefficient s p q x) a b) ν :=
    (S.integrable_physicalProduct x (p.scan a) (q.scan b) ν ho hx).congr
      (ho.mono fun s h => S.sector_scan s p q x h a b)
  exact Bell.integrable_fringe_coefficients (hi 0 0) (hi 0 Real.pi) (hi 0 (Real.pi / 2))

/-- Source averaging precedes any adjustment of the settings. -/
theorem observed_eq : S.observed p q x ν =
    Bell.fringe (S.observedBackground p q x ν) (S.observedCoefficient p q x ν) := by
  obtain ⟨hb, hk⟩ := S.integrable_sector_coefficients p q x ν ho hx
  funext a b
  rw [observed, S.mixed_product x _ _ ν ho hx, observedBackground, observedCoefficient,
    ← Bell.integral_fringe hb hk]
  exact integral_congr_ae (ho.mono fun s h => S.sector_scan s p q x h a b)

/-- Population correlations at three phase pairs determine all the coefficients. -/
theorem observed_recover :
    let C := S.observed p q x ν
    let B := S.observedBackground p q x ν
    let K := S.observedCoefficient p q x ν
    (C 0 0 + C 0 Real.pi) / 2 = B ∧ (C 0 0 - C 0 Real.pi) / 2 = K.re ∧
      C 0 (Real.pi / 2) - B = K.im := by
  rw [S.observed_eq p q x ν ho hx]
  exact Bell.fringe_recover _ _

/-- The original settings already determine the whole fringe. Their
middle two correlations coincide. The three distinct phase sums give
the mean and both quadratures. These are population identities,
with no inference from estimated means. -/
theorem observed_preset_recover :
    let C := S.observed p q x ν
    let B := S.observedBackground p q x ν
    let K := S.observedCoefficient p q x ν
    let c₀₀ := C 0 (3 * Real.pi / 4)
    let c₀₁ := C 0 (5 * Real.pi / 4)
    let c₁₀ := C (Real.pi / 2) (3 * Real.pi / 4)
    let c₁₁ := C (Real.pi / 2) (5 * Real.pi / 4)
    c₀₁ = c₁₀ ∧ (c₀₀ + c₁₁) / 2 = B ∧
      c₁₁ - c₀₁ = Real.sqrt 2 * K.re ∧ c₀₀ - c₀₁ = Real.sqrt 2 * K.im := by
  rw [S.observed_eq p q x ν ho hx]
  simp only [Bell.fringe, Complex.mul_re, Bragg.ph, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, zero_add]
  rw [show Real.pi / 2 + 3 * Real.pi / 4 = 5 * Real.pi / 4 by ring,
    show Real.pi / 2 + 5 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact ⟨rfl, by ring, by ring, by ring⟩

/-- The original signed test at phases 0, π/2 and 3π/4, 5π/4 needs
only the real part of the observed coefficient. -/
theorem observed_fixed :
    S.mixedCHSH x ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) =
      2 * S.observedBackground p q x ν - 2 * Real.sqrt 2 * (S.observedCoefficient p q x ν).re := by
  change Bell.bellS (S.observed p q x ν) 0 (Real.pi / 2) (3 * Real.pi / 4)
    (5 * Real.pi / 4) = _
  rw [S.observed_eq p q x ν ho hx, Bell.bellS_fringe_fixed]

/-- No choice of the four phases exceeds the optimum for the averaged coefficient. -/
theorem observed_le (a₀ a₁ b₀ b₁ : ℝ) :
    Bell.bellS (S.observed p q x ν) a₀ a₁ b₀ b₁ ≤
      2 * S.observedBackground p q x ν + 2 * Real.sqrt 2 * ‖S.observedCoefficient p q x ν‖ := by
  rw [S.observed_eq p q x ν ho hx]
  exact Bell.bellS_fringe_le _ _ _ _ _ _

/-- With the two settings on each arm in quadrature, shifting Bob's
pair together attains the maximum, including at zero visibility. -/
theorem observed_max (a b : ℝ) :
    IsGreatest (Set.range fun h => Bell.bellS (S.observed p q x ν)
      a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2))
      (2 * S.observedBackground p q x ν + 2 * Real.sqrt 2 * ‖S.observedCoefficient p q x ν‖) := by
  rw [S.observed_eq p q x ν ho hx]
  exact Bell.fringe_max _ _ a b

/-- The phase adjustment is chosen from the integrated coefficient and
the reference phases alone. No event-by-event information is needed. -/
theorem observed_shift (a b : ℝ) :
    let h := Bell.fringeShift (S.observedCoefficient p q x ν) a b
    Bell.bellS (S.observed p q x ν) a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2) =
      2 * S.observedBackground p q x ν + 2 * Real.sqrt 2 * ‖S.observedCoefficient p q x ν‖ := by
  rw [S.observed_eq p q x ν ho hx]
  exact Bell.bellS_fringe_optimal _ _ a b

/-- Exact criterion for a signed violation with one common phase adjustment. -/
theorem observed_violation_iff (a b : ℝ) :
    (∃ h, 2 < Bell.bellS (S.observed p q x ν)
      a (a + Real.pi / 2) (b + h) (b + h + Real.pi / 2)) ↔
      1 < S.observedBackground p q x ν + Real.sqrt 2 * ‖S.observedCoefficient p q x ν‖ := by
  rw [S.observed_eq p q x ν ho hx]
  exact Bell.fringe_violation_iff _ _ a b

end
end PhyslibColdAtoms.Scattering.KickSelection
