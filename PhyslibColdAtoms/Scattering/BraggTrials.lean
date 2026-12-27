/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellRecord
import PhyslibColdAtoms.Scattering.EveryBraggPair

/-!
# How often do two recorded Bragg scores disagree?

## Overview

The score change X relative to two missed detections is nonzero only
when the two scores disagree. Write f for the probability of admission.
Every rejection gives two misses, so the second moment of X is at most f.

A sharper estimate uses the fourth setting pair. Conditionally on admission,
its disagreement probability is at most 0.85. Indeed, if exactly one atom
is on the negative port, it must be detected. If both are on the negative
port, exactly one must be detected. The fourth setting pair has probability
one quarter, and only there can X be positive. When CHSH reaches at least
two, the mean of X is nonnegative and the second moment is at most 0.425 f.

## Key results

* `KickSelection.bellLaw` samples the four full detector tables.
* `KickSelection.double_miss` counts every rejection as a double miss.
* `KickSelection.correlation_lower` uses the independent detector losses.
* `KickSelection.change_sq_bound` bounds the second moment of X for any
  such test with CHSH at least two.

## Hypotheses

One pair per trial with opposite momenta and a common admission decision
before the uniform independent settings. Both detectors have independent
85% efficiency. Rung one is the only negative port. Every nonempty packet
and every admissible choice of the window and four pulses are allowed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Bell
noncomputable section

/-- Two Bragg observations with independent 85% detection disagree on
at most 85% of the input weight, including unequal local detunings. -/
theorem clickProduct_kickClicks_lower {α β : ℝ} (p : CertifiedPulse α) (q : CertifiedPulse β)
    (u w : ℂ) :
    -0.7 * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤ clickProduct (kickClicks p q u w) := by
  rw [clickProduct_kickClicks]
  obtain ⟨hT, hA, hB, hC⟩ := BraggPair.outcome_scores p q u w
  rw [← hT, ← hA, ← hB, ← hC]
  linarith only [BraggPair.outcome_nonneg p q u w 0 0,
    BraggPair.outcome_nonneg p q u w 1 1]

namespace KickSelection

variable (S : KickSelection)

/-- Rejection entails two misses. The admitted subensemble can also give two misses. -/
theorem double_miss {α β : ℝ} (p : KickSetting α) (q : KickSetting β)
    (x : SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
    1 - pairedWeight S.labels x / ‖x‖ ^ 2 ≤ S.table p q x none none := by
  have h : 0 ≤ ∫ k in S.labels, S.counts p q x k none none :=
    integral_nonneg fun k => (kickClicks_law (S.pulse p k) (S.pulse q k)
      (x k) (x (k + kickQ))).1 none none
  simp only [table, and_self, ite_true]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hx, one_mul]
  linarith only [h, S.weight_add_outside x]

/-- At each setting, the probability of unequal scores is at most 85% of
the admitted fraction. Expressed as a lower bound on the full correlation. -/
theorem correlation_lower {α β : ℝ} (p : KickSetting α) (q : KickSetting β)
    (x : SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
    1 - 1.7 * (pairedWeight S.labels x / ‖x‖ ^ 2) ≤ clickProduct (S.table p q x) := by
  have h : (∫ k in S.labels, -0.7 * kickInput x k) ≤ ∫ k in S.labels, S.corr p q x k :=
    integral_mono ((integrable_kickInput x).const_mul _).integrableOn
      (S.integrable_corr p q x) fun k =>
        clickProduct_kickClicks_lower (S.pulse p k) (S.pulse q k) (x k) (x (k + kickQ))
  rw [integral_const_mul] at h
  rw [S.clickProduct_table]
  change -0.7 * pairedWeight S.labels x ≤ _ at h
  rw [← mul_div_assoc, sub_le_iff_le_add, ← add_div, le_div_iff₀ hx, one_mul]
  linarith only [h, S.weight_add_outside x]

variable (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
  (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4))
  (x : SquareIntegrable)

/-- The four full laws of a Bragg test with independent, fair local settings.
The denominator counts all pairs, including the ones outside the filter. -/
def bellLaw (hx : 0 < ‖x‖ ^ 2) : BellLaw where
  cell
    | false, false => S.table a c x
    | false, true => S.table a d x
    | true, false => S.table b c x
    | true, true => S.table b d x
  nonneg i j := by cases i <;> cases j <;> exact (S.table_law _ _ x hx).1
  total i j := by cases i <;> cases j <;> exact (S.table_law _ _ x hx).2

/-- The law preserves the sign and the setting order of the Bragg expectation. -/
theorem bellLaw_chsh (hx : 0 < ‖x‖ ^ 2) :
    (S.bellLaw a b c d x hx).chsh = S.chsh a b c d x := rfl

/-- A common lower bound on double misses over the four setting pairs. -/
theorem bellLaw_double_miss (hx : 0 < ‖x‖ ^ 2) (i j : Bool) :
    1 - pairedWeight S.labels x / ‖x‖ ^ 2 ≤ (S.bellLaw a b c d x hx).cell i j none none := by
  cases i <;> cases j <;> exact S.double_miss _ _ x hx

/-- At CHSH values at least two, the second moment of the change in wins
is at most 42.5% of the admission probability. -/
theorem change_sq_bound (hx : 0 < ‖x‖ ^ 2) (hs : 2 ≤ S.chsh a b c d x) :
    (∫ s, BellLaw.change s ^ 2 ∂(S.bellLaw a b c d x hx).shot) ≤
      0.425 * (pairedWeight S.labels x / ‖x‖ ^ 2) := by
  have h := (S.bellLaw a b c d x hx).change_moments
  rw [BellLaw.change_mean, bellLaw_chsh] at h
  change _ = (1 - clickProduct (S.table b d x)) / 4 at h
  linarith only [h, hs, S.correlation_lower b d x hx]

end KickSelection
end
end PhyslibColdAtoms.Scattering
