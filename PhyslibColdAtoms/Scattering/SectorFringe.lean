/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderFringe
import PhyslibColdAtoms.Scattering.BoostTable

/-!
# Phase scan of the full packet at fixed total momentum

## Overview

Add the weighted scores of all jointly accepted ladders. Their complex
coefficients have to be added with their phases intact. Only the real
background receives contributions from one-sided and rejected pairs.
Divide once by the entire incident weight.

## Key results

* `KickSelection.block_scan` integrates the exact interference term over
  any block of labels. Three integrable scores suffice to justify both
  coefficient integrals.
* `KickSelection.sector_scan` expresses the recorded correlation at
  total momentum 2s, including every outcome, as a single harmonic.

## Hypotheses

The local windows pass both input rungs together. The geometry stays
fixed across settings and each station varies only its phase. The two
arms use independent 85% detectors. The normalised interpretation needs
positive incident weight, although the identity also holds at zero.
-/

namespace PhyslibColdAtoms.Scattering.KickSelection

open MeasureTheory PhyslibQuantumMechanics
noncomputable section

variable (S : KickSelection) (s : Space3) (p q : KickSetting 0) (x : SquareIntegrable)

/-- Local constant term with opposite Doppler shifts. -/
def backgroundAt (k : Space3) : ℝ :=
  ladderBackground (S.pulse p (k + s)) (S.pulse q (k + -s)) (x k) (x (k + kickQ))

/-- Local interference term in the convention exp(−i(a+b)). -/
def coefficientAt (k : Space3) : ℂ :=
  ladderCoefficient (S.pulse p (k + s)) (S.pulse q (k + -s)) (x k) (x (k + kickQ))

/-- Pointwise fringe on a single jointly accepted ladder. -/
theorem productAt_scan (a b : ℝ) (k : Space3) :
    S.productAt s (p.scan a) (q.scan b) x k =
      Bell.fringe (S.backgroundAt s p q x k) (S.coefficientAt s p q x k) a b := by
  unfold productAt backgroundAt coefficientAt
  rw [clickProduct_kickClicks, pulse_scan, pulse_scan, ← ladderScore_scan]
  rfl

/-- Three phase pairs give integrable coefficients without a lower
bound on the weight of an individual ladder. -/
lemma integrable_block_coefficients (W : Set Space3) :
    IntegrableOn (S.backgroundAt s p q x) W ∧ IntegrableOn (S.coefficientAt s p q x) W := by
  have hi (a b : ℝ) := S.integrable_productAt s W (p.scan a) (q.scan b) x
  have he (a b : ℝ) : S.productAt s (p.scan a) (q.scan b) x =
      fun k => Bell.fringe (S.backgroundAt s p q x k) (S.coefficientAt s p q x k) a b :=
    funext (S.productAt_scan s p q x a b)
  simp only [he] at hi
  exact Bell.integrable_fringe_coefficients (hi 0 0) (hi 0 Real.pi) (hi 0 (Real.pi / 2))

/-- Integrate over relative momenta before taking a modulus or
normalising. This is the contribution from jointly admitted pairs. -/
theorem block_scan (W : Set Space3) (a b : ℝ) :
    clickProduct (S.block s W (p.scan a) (q.scan b) x) =
      Bell.fringe (∫ k in W, S.backgroundAt s p q x k)
        (∫ k in W, S.coefficientAt s p q x k) a b := by
  obtain ⟨hb, hk⟩ := S.integrable_block_coefficients s p q x W
  rw [block_product, ← Bell.integral_fringe hb hk]
  simp only [productAt_scan]

/-- Baseline in a single sector. Outside the joint region the score
product is positive except for one-sided negative detections. -/
def sectorBackground : ℝ :=
  ((∫ k in S.joint s, S.backgroundAt s p q x k) +
    (‖x‖ ^ 2 - pairedWeight (S.joint s) x) -
    2 * (S.single s p x (some 1) + S.single (-s) q x (some 1))) / ‖x‖ ^ 2

/-- Only joint admissions contribute to the sector's harmonic. -/
def sectorCoefficient : ℂ :=
  (∫ k in S.joint s, S.coefficientAt s p q x k) / ((‖x‖ ^ 2 : ℝ) : ℂ)

/-- The full detector table at fixed total momentum gives exactly one
harmonic when the two local phase settings are scanned. -/
theorem sector_scan (h : S.Overlap s) (a b : ℝ) :
    clickProduct (S.boostTable s x (p.scan a) (q.scan b)) =
      Bell.fringe (S.sectorBackground s p q x) (S.sectorCoefficient s p q x) a b := by
  rw [S.boost_product s x _ _ h, block_scan, single_scan, single_scan]
  unfold sectorBackground sectorCoefficient Bell.fringe
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
  ring

end
end PhyslibColdAtoms.Scattering.KickSelection
