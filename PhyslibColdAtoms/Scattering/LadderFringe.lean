/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoostReadout
import PhyslibQuantumMechanics.Nonlocality.BraggContrast

/-!
# A phase scan with two inefficient detectors

## Overview

Hold the drive and the calibration offset fixed on each arm. A phase
scan changes only the interference between the two occupied inputs.
A miss gives a positive score, so independent 85% detection reduces
the complex coefficient by the square of the efficiency. Singles and
double misses change only the background.

## Key results

* `ladderScore_scan` gives the exact raw correlation, even when both
  incident amplitudes vanish.
* `KickSelection.pulse_scan` keeps the frequency of every rung fixed.
* `KickSelection.single_scan` shows that a one-sided negative click has
  constant weight across the scan. `KickSelection.single_calibrated`
  bounds that weight even if the calibration varies.

## Hypotheses

One calibrated square pulse per arm, with the duration and the frequency
bounds of the full Bragg ladder. The two arms may have different drives
and detunings. Only rung one has negative score. The result does not
allow a new calibration error at every phase.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Bell
noncomputable section

/-- Increase the actual and intended phases by the same amount. -/
def KickSetting.scan (p : KickSetting 0) (a : ℝ) : KickSetting a :=
  ⟨p.drive, p.phase + a, by simpa using p.calibration⟩

/-- The zero setting is exactly the original calibrated pulse. -/
theorem KickSetting.scan_zero (p : KickSetting 0) : p.scan 0 = p := by
  simp [scan]

/-- A scan with no initial error is nominal at every phase. -/
@[simp] theorem KickSetting.nominal_scan (a : ℝ) :
    (KickSetting.nominal 0).scan a = KickSetting.nominal a := by
  simp [scan, nominal]

variable (p q : CertifiedPulse 0) (u w : ℂ)

/-- Phase-independent part of the joint score, including single and double misses. -/
def ladderBackground : ℝ :=
  (17/20)^2 * BraggPair.scoreBackground p q u w +
    ((17/20)*(3/20)*(BraggPair.singleScore p u w + BraggPair.singleScore q u w) +
      (3/20)^2 * (‖u‖^2 + ‖w‖^2))

/-- The interference term needs a detection at both stations. -/
def ladderCoefficient : ℂ :=
  (((17/20)^2 : ℝ) : ℂ) * BraggPair.scoreCoefficient p q u w

/-- Exact product score after detector loss on a pair of ladders.
The amplitudes may have any relative phase and weight. -/
theorem ladderScore_scan (a b : ℝ) :
    ladderScore (p.scan a) (q.scan b) u w =
      PhyslibQuantumMechanics.Bell.fringe (ladderBackground p q u w) (ladderCoefficient p q u w) a b := by
  rw [ladderScore, BraggPair.singleScore_scan, BraggPair.singleScore_scan,
    BraggPair.jointScore_scan, add_assoc, fringe_affine]
  rfl

private lemma negative_marginal {α β : ℝ} (l : CertifiedPulse α) (r : CertifiedPulse β) :
    ∑ j, kickClicks l r u w (some 1) j =
      (17/40) * (‖u‖ ^ 2 + ‖w‖ ^ 2 - BraggPair.singleScore l u w) := by
  obtain ⟨ht, ha, _, _⟩ := BraggPair.outcome_scores l r u w
  simp only [kickClicks, Fintype.sum_option, lossyProb, Fin.sum_univ_two]
  linarith only [ht, ha]

open scoped InnerProductSpace in
private lemma single_bound {α : ℝ} (l : CertifiedPulse α) :
    -(0.02 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) ≤ BraggPair.singleScore l u w := by
  open BraggPair in
    have h := (Complex.abs_re_le_norm
      (⟪input u w, left l u w - idealLeft α u w⟫_ℂ)).trans
      ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_left_sub_idealLeft_le l u w) (norm_nonneg _)))
    rw [inner_sub_right, Complex.sub_re, inner_input_left, inner_input_idealLeft, sub_zero,
      norm_input, ← mul_assoc, mul_comm _ (0.0199 : ℝ), mul_assoc, ← sq,
      Real.sq_sqrt (by positivity)] at h
    linarith only [(abs_le.mp h).1, sq_nonneg ‖u‖, sq_nonneg ‖w‖]

namespace KickSelection

variable (S : KickSelection) (p q : KickSetting 0)

/-- The scan commutes with constructing a pulse from a local momentum. -/
theorem pulse_scan (a : ℝ) (k : Space3) :
    S.pulse (p.scan a) k = (S.pulse p k).scan a := by
  rfl

/-- One-sided admissions contribute a constant negative-click weight.
The partner's setting drops out before integration. -/
theorem single_scan (s : Space3) (x : SquareIntegrable) (a : ℝ) :
    S.single s (p.scan a) x (some 1) = S.single s p x (some 1) := by
  unfold single block
  rw [← integral_finsetSum _ fun j _ =>
    S.integrable_block s (S.solo s) (p.scan a) (.nominal 0) x (some 1) j,
    ← integral_finsetSum _ fun j _ =>
    S.integrable_block s (S.solo s) p (.nominal 0) x (some 1) j]
  simp only [negative_marginal, pulse_scan, BraggPair.singleScore_scan]

/-- At most 43.35% of one-sided admissions give a negative click on
the active arm. This uses its calibration even on unbalanced inputs. -/
theorem single_calibrated (s : Space3) {α : ℝ} (l : KickSetting α) (x : SquareIntegrable) :
    S.single s l x (some 1) ≤ 0.4335 * pairedWeight (S.solo s) x := by
  unfold single block pairedWeight
  have hi (j : Click) := S.integrable_block s (S.solo s) l (.nominal 0) x (some 1) j
  rw [← integral_finsetSum _ fun j _ => hi j, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => hi j)
    ((integrable_kickInput x).const_mul _).integrableOn (fun k => ?_)
  simp only [negative_marginal, kickInput]
  linarith only [single_bound (x k) (x (k + kickQ)) (S.pulse l (k + s))]

end KickSelection

end
end PhyslibColdAtoms.Scattering
