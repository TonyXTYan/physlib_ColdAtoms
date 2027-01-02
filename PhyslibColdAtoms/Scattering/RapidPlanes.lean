/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScorePlanes

/-!
# Supporting planes for a faster approach to the outgoing shell

## Overview

With a sharper flight estimate the trial count and the CHSH excess
favour different values of the two error amplitudes. Use a separate
affine function for each comparison. Nonnegative squares about the
two reference points verify the inequalities over the whole quadrant,
including the effect of rounding the coefficients.

## Key results

* `StripDesign.Tuned.ratePlane_sq` connects the trial comparison
  with the second moment polynomial.
* `StripDesign.Tuned.signalPlane_sq` connects the excess comparison
  with the relative weight seen by the filters.

## Hypotheses

The variables p and q are nonnegative. The trial comparison also
requires a nonnegative upper bound on the scan excess. Applying these
algebraic inequalities to the physical experiment requires the
corresponding weight and scan estimates.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign.Tuned

noncomputable section

/-- Affine target for the trial count comparison. -/
def ratePlane (p q : ℝ) : ℝ :=
  0.95406995774190 + 2.57667515915392 * p + 5.34678042991206 * q

/-- Affine target for the all-pair CHSH excess comparison. -/
def signalPlane (p q : ℝ) : ℝ :=
  1.17110947981558 + 1.26011639908877 * p + 2.63975011586235 * q

private def rateCap (p q : ℝ) : ℝ :=
  0.102239625511771 + 0.0043997789306644 * p + 0.0214079336612159 * q

local notation "p₀" => (0.00168099822598329434 : ℝ)
local notation "q₀" => (0.07935771288510225743 : ℝ)

private lemma rate_cap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    room p q * ratePlane p q ≤ rateCap p q := by
  unfold room ratePlane rateCap
  -- The first four squares control the cubic terms. The last two allow
  -- for rounding the slopes at the reference point.
  linarith only [mul_nonneg hp (sq_nonneg (p - p₀)), mul_nonneg hq (sq_nonneg (q - q₀)),
    mul_nonneg hq (sq_nonneg (p - p₀)), mul_nonneg hp (sq_nonneg (q - q₀)),
    sq_nonneg ((p - p₀) + (q - q₀)), sq_nonneg (p - p₀), sq_nonneg (q - q₀),
    sq_nonneg (p - p₀ - 0.000000001), sq_nonneg (q - q₀ - 0.000000001)]

/-- The squared product of the scan bound and the affine trial target
is bounded by the scaled second moment polynomial. -/
theorem ratePlane_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ room p q) :
    (room p q * ratePlane p q) ^ 2 ≤ 0.02886310847029780 *
      (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) - room p q / 8) * (1 + q ^ 2)) := by
  have ht : 0 ≤ ratePlane p q := by unfold ratePlane; positivity
  refine (pow_le_pow_left₀ (mul_nonneg hr ht) (rate_cap hp hq) 2).trans ?_
  unfold rateCap room
  linarith only [sq_nonneg (p * q ^ 2 - p₀ * q₀ ^ 2), sq_nonneg (p * q - p₀ * q₀),
    sq_nonneg (q ^ 2 - q₀ ^ 2), mul_nonneg hp (sq_nonneg (q - q₀)),
    sq_nonneg ((p - p₀) - (q - q₀)), sq_nonneg (p - p₀), sq_nonneg (q - q₀), hp, hq]

private def signalCap (p q : ℝ) : ℝ :=
  0.118552409461593 - 0.09472880043276 * p - 0.18204988399076 * q

local notation "p₁" => (0.00170810533655259 : ℝ)
local notation "q₁" => (0.07934738824652056 : ℝ)

private lemma signal_cap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    room p q * signalPlane p q ≤ signalCap p q := by
  unfold room signalPlane signalCap
  linarith only [mul_nonneg hp (sq_nonneg (p - p₁)), mul_nonneg hq (sq_nonneg (q - q₁)),
    mul_nonneg hq (sq_nonneg (p - p₁)), mul_nonneg hp (sq_nonneg (q - q₁)),
    sq_nonneg ((p - p₁) + (q - q₁)), sq_nonneg (p - p₁), sq_nonneg (q - q₁),
    sq_nonneg (p - p₁ - 0.000000001), sq_nonneg (q - q₁ - 0.000000001)]

/-- For the excess comparison only one copy of the scan bound enters.
The right side includes the relative weight of one-sided admissions. -/
theorem signalPlane_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    room p q * signalPlane p q ^ 2 ≤ 0.14282807782251384 * (1 + q ^ 2) := by
  have ht : 0 ≤ signalPlane p q := by unfold signalPlane; positivity
  rw [sq (signalPlane p q), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (signal_cap hp hq) ht).trans ?_
  unfold signalCap signalPlane
  linarith only [sq_nonneg ((p - p₁) + 2.25 * (q - q₁)), sq_nonneg (p - p₁),
    sq_nonneg (q - q₁), sq_nonneg (p - p₁ - 0.000000001),
    sq_nonneg (q - q₁ - 0.000000001)]

end

end PhyslibColdAtoms.Scattering.StripDesign.Tuned
