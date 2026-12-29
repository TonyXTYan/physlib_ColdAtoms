/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellSignErrors

/-!
# A sufficient incident count from two score estimates

## Overview

A single hidden fraction u may control both the CHSH excess and the
disagreement probability. If only a positive lower bound f on u is
available, it is essential to keep the same u until after taking the
ratio of these estimates. Then f enters the required run length just
once. The test itself uses neither u nor f.

## Key results

* `BellLaw.SignBudget` gives two polynomial checks on the incident count.
* `BellLaw.sign_errors_of_moments` uses the first two moments of the
  score change directly.
* `BellLaw.sign_errors_of_fourth` bounds both errors of the same sign
  test by 5%, using the score and the correlation at the fourth setting.

## Hypotheses

Fix n in advance. Use independent, identically distributed pairs with
independent fair settings and a local hidden-variable null. For a common
u ≥ f the alternative has score at least 2 + zu and fourth correlation
at least 1 − 4(v + z/8)u. Here z is nonnegative and v is positive.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory PhyslibQuantumMechanics.Bell
noncomputable section

/-- Sufficient count for the fixed sign test, using an admission floor f,
an excess coefficient z and a second moment coefficient v. -/
def SignBudget (n : ℕ) (f z v : ℝ) : Prop :=
  420 ≤ (n : ℝ) * f * z / 8 ∧ 64 * 3.325 ^ 2 * v ≤ (n : ℝ) * f * z ^ 2

/-- Raising the prespecified incident count preserves both inequalities. -/
theorem SignBudget.mono {n n' : ℕ} {f z v : ℝ} (h : SignBudget n f z v)
    (hf : 0 ≤ f) (hz : 0 ≤ z) (hn : n ≤ n') : SignBudget n' f z v :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- A lower bound on the mean change and an upper bound on its second
moment suffice when both scale with the same unknown fraction u. -/
theorem sign_errors_of_moments (Q L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} {f z v u : ℝ} (hf : f ≤ u) (hz : 0 ≤ z) (hv : 0 < v)
    (he : z * u / 8 ≤ ∫ s, change s ∂Q.shot) (hp : Q.activity ≤ v * u)
    (hn : SignBudget n f z v) : L.ControlsErrors Q (signReject n) := by
  let d := 2 * Q.signChance - 1
  let x := n * Q.activity
  have hμ : z * u ≤ 8 * (d * Q.activity) := by
    unfold d
    linarith only [he, Q.activity_mul_sign]
  have hnz : (n : ℝ) * f * z ≤ 8 * (d * x) := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n : ℝ) * z)]
  have hy : 420 ≤ d * x := by linarith only [hn.1, hnz]
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) Q.activity_mem.1
  have hd : 0 < d := pos_of_mul_pos_left (by linarith only [hy]) hx
  have hu : 0 < u := by
    have hx' : 0 < x := pos_of_mul_pos_right (by linarith only [hy]) hd.le
    have hp' : 0 < Q.activity := pos_of_mul_pos_right hx' (Nat.cast_nonneg n)
    exact pos_of_mul_pos_right (hp'.trans_le hp) hv.le
  have hdz : z ≤ 8 * d * v := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [hμ, mul_le_mul_of_nonneg_left hp hd.le]
  refine ⟨L.sign_false_alarm hl n, Q.sign_miss hy ?_⟩
  change 3.325 ^ 2 ≤ d ^ 2 * x
  apply le_of_mul_le_mul_right _ hv
  have h := mul_le_mul hnz hdz hz (by positivity)
  linarith only [h, hn.2]

/-- Both errors are controlled, with the score and fourth correlation
bounds evaluated at a common fraction u of incident pairs. -/
theorem sign_errors_of_fourth (Q L : BellLaw) (hl : L.IsLocal)
    {n : ℕ} {f z v u : ℝ} (hf : f ≤ u) (hz : 0 ≤ z) (hv : 0 < v)
    (hs : 2 + z * u ≤ Q.chsh)
    (hc : 1 - 4 * (v + z / 8) * u ≤ clickProduct (Q.cell true true))
    (hn : SignBudget n f z v) : L.ControlsErrors Q (signReject n) := by
  refine Q.sign_errors_of_moments L hl hf hz hv ?_ ?_ hn
  · rw [change_mean]
    linarith only [hs]
  · have he := Q.change_moments
    rw [change_mean] at he
    unfold activity
    linarith only [hs, hc, he]


end
end PhyslibColdAtoms.Scattering.BellLaw
