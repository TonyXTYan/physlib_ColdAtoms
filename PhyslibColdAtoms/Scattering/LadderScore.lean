/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SplitterStability
import PhyslibQuantumMechanics.Nonlocality.BraggPair

/-!
# Four calibrated Bragg measurements on a coherent pair

## Overview

Each of the four pulses acts on a whole momentum ladder. Rung one
is the only negative port. Population on every other rung stays in the
normalisation. The signed vectors for the two atoms belong to one tensor
product, so a local setting is represented by the same vector in both
correlations that use it.

## Key results

* `ladderScore` includes independent 85% detection and a score of +1 for
  a miss.
* `ladderScore_lower` gives a lower bound on the weighted CHSH score
  for any complex amplitudes on the two paired inputs.

## Hypotheses

The two incident branches occupy rungs 00 and 11. Each pulse satisfies
the square-pulse calibration, detuning and gap bounds of
`CertifiedPulse`. The two ladders evolve independently. The effective
model has no spontaneous emission.
-/

namespace PhyslibColdAtoms.Scattering

open PhyslibQuantumMechanics.Bragg BraggPair
open scoped InnerProductSpace ComplexConjugate

noncomputable section

private abbrev realPairInner : InnerProductSpace ℝ BraggPair.Space :=
  InnerProductSpace.rclikeToReal ℂ BraggPair.Space

attribute [local instance] realPairInner

private lemma inner_re (x y : BraggPair.Space) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := rfl

private lemma phases (z : ℂ) :
    -(z * ph (-(0 + 3 * Real.pi / 4))).re * 2 +
    -(z * ph (-(0 + 5 * Real.pi / 4))).re * 2 +
    -(z * ph (-(Real.pi / 2 + 3 * Real.pi / 4))).re * 2 -
    -(z * ph (-(Real.pi / 2 + 5 * Real.pi / 4))).re * 2 = 4 * √2 * z.re := by
  have hi (x : ℝ) : (ph x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
  simp only [Complex.mul_re, ph_re, hi, Real.cos_neg, Real.sin_neg,
    show 0 + 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    show 0 + 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
    show Real.pi / 2 + 3 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring,
    show Real.pi / 2 + 5 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.cos_add_pi, Real.cos_two_pi_sub,
    Real.sin_pi_sub, Real.sin_add_pi, Real.sin_two_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private lemma ideal_sum (u w : ℂ) :
    vectorCHSH (idealLeft 0 u w) (idealLeft (Real.pi / 2) u w)
      (idealRight (3 * Real.pi / 4) u w) (idealRight (5 * Real.pi / 4) u w) =
      2 * √2 * (‖u‖ ^ 2 + ‖w‖ ^ 2 - ‖u - w‖ ^ 2) := by
  simp only [vectorCHSH, inner_re, inner_idealLeft_idealRight]
  rw [phases, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Weighted product of the two detector scores. A detector miss gives
`+1`, so the two terms for a single miss use the local scores. -/
def ladderScore {α β : ℝ} (p : CertifiedPulse α) (q : CertifiedPulse β) (u w : ℂ) : ℝ :=
  (17/20)^2 * jointScore p q u w +
  (17/20)*(3/20)*(singleScore p u w + singleScore q u w) +
  (3/20)^2 * (‖u‖^2 + ‖w‖^2)

private lemma left_expectation {α : ℝ} (p : CertifiedPulse α) (u w : ℂ) :
    ⟪left p u w, input u w⟫_ℝ = singleScore p u w := by
  rw [real_inner_comm, inner_re, inner_input_left]

private lemma right_expectation {β : ℝ} (q : CertifiedPulse β) (u w : ℂ) :
    ⟪right q u w, input u w⟫_ℝ = singleScore q u w := by
  rw [real_inner_comm, inner_re, inner_input_right]

/-- A local bound independent of the offset. The amplitudes can have
unequal moduli, arbitrary relative phase or zero weight. -/
theorem ladderScore_lower (a : CertifiedPulse 0) (b : CertifiedPulse (Real.pi / 2))
    (c : CertifiedPulse (3 * Real.pi / 4)) (d : CertifiedPulse (5 * Real.pi / 4))
    (u w : ℂ) :
    2.0698 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - 2.555 * ‖u - w‖ ^ 2 ≤
      ladderScore a c u w + ladderScore a d u w +
      ladderScore b c u w - ladderScore b d u w := by
  let T := ‖u‖ ^ 2 + ‖w‖ ^ 2
  have hn {x : BraggPair.Space} (h : ‖x‖ = √T) : ‖x‖ ^ 2 = T := by
    rw [h, Real.sq_sqrt (by unfold T; positivity)]
  have herr {x : BraggPair.Space} (h : ‖x‖ ≤ 0.0199 * √T) : ‖x‖ ≤ 0.02 * √T :=
    h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg T))
  have hl := lossyCHSH_lower (hn (norm_input u w)) (sq_nonneg ‖u - w‖)
    (hn (norm_idealLeft 0 u w)) (hn (norm_idealLeft (Real.pi / 2) u w))
    (hn (norm_idealRight (3 * Real.pi / 4) u w)) (hn (norm_idealRight (5 * Real.pi / 4) u w))
    (hn (norm_left a u w)) (hn (norm_left b u w)) (hn (norm_right c u w)) (hn (norm_right d u w))
    (herr (norm_left_sub_idealLeft_le a u w)) (herr (norm_left_sub_idealLeft_le b u w))
    (herr (norm_right_sub_idealRight_le c u w)) (herr (norm_right_sub_idealRight_le d u w))
    (by rw [real_inner_comm, inner_re, inner_input_idealLeft])
    (by rw [real_inner_comm, inner_re, inner_input_idealRight]) (ideal_sum u w)
  refine hl.trans_eq ?_
  rw [left_expectation, right_expectation]
  simp only [T, vectorCHSH, inner_re, inner_left_right, ladderScore]
  ring

end

end PhyslibColdAtoms.Scattering
