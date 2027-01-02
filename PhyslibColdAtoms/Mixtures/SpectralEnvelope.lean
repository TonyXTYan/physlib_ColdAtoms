/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CoherentScaling

/-!
# A bound uniform in the energy gap

## Overview

When counting modes near a variable energy gap y, the radius of the
corresponding shell can grow as the square root of |y|. A factor of
log(tQ²) multiplies this radius in the sum over energy intervals.

The logarithm grows at most as a constant times the fourth root of tQ.
Completing the square bounds the product of the radius and the logarithm
by a term proportional to Q and a term proportional to √(t/Q) times |y|.
This separates the part independent of y from the part linear in |y|.

## Key results

* `exists_spectral_envelope` gives the bound with one constant valid
  for all gaps, times, box sizes and cut-offs in the stated range.

## Hypotheses

The coefficients are nonnegative. The observation time t and cut-off Q
are at least one, the side L is positive and t/L is at most one.
The gap y may be positive, negative or zero.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Real

private lemma sqrt_log_le {t Q : ℝ} (ht : 1 ≤ t) (hQ : 1 ≤ Q) (y : ℝ) :
    √|y| * log (t * Q ^ 2) ≤ 4 * (Q + √(t / Q) * |y|) := by
  have ht' := zero_lt_one.trans_le ht
  have hQ' := zero_lt_one.trans_le hQ
  have hlog : log (t * Q ^ 2) ≤ 8 * √(√(t * Q)) := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < √(√(t * Q)))
    rw [log_sqrt (sqrt_nonneg _), log_sqrt (by positivity), log_mul ht'.ne' hQ'.ne'] at h
    rw [log_mul ht'.ne' (by positivity), log_pow, Nat.cast_ofNat]
    linarith [log_nonneg ht]
  have he : √(t * Q) = Q * √(t / Q) := by
    rw [show t * Q = Q * Q * (t / Q) by field_simp,
      sqrt_mul (by positivity), sqrt_mul_self hQ'.le]
  have h : 2 * √(√(t * Q)) * √|y| ≤ Q + √(t / Q) * |y| := by
    apply le_of_mul_le_mul_left _ hQ'
    have hs := sq_nonneg (Q - √(√(t * Q)) * √|y|)
    rw [sub_sq, mul_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt (abs_nonneg _), he] at hs
    rw [he]
    linarith
  refine (mul_le_mul_of_nonneg_left hlog (sqrt_nonneg _)).trans ?_
  linarith

/-- **Uniform bound with linear dependence on the magnitude of the gap.**
A radius bounded by d + f√|y| gives a logarithmic term and a term from
the finite lattice spacing. One constant depending only on the five
coefficients controls both contributions for every y. -/
theorem exists_spectral_envelope {a b c d f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hf : 0 ≤ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t Q : ℝ}, 0 < L → 1 ≤ t → 1 ≤ Q → t / L ≤ 1 → ∀ y : ℝ,
      let B := d + f * √|y|
      a * Q + b * B * log (t * Q ^ 2) + c * B ^ 2 * (t / L) ≤
        C * (Q + log t) + C * (√(t / Q) + t / L) * |y| := by
  let C := 1 + a + b * (2 * d + 4 * f) + c * (2 * (d ^ 2 + f ^ 2))
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro L t Q hL ht hQ hratio y B
  have ht' := zero_lt_one.trans_le ht
  have hQ' := zero_lt_one.trans_le hQ
  have hlt := log_nonneg ht
  let D := Q + log t + (√(t / Q) + t / L) * |y|
  have hD : Q + log t ≤ D := le_add_of_nonneg_right (by positivity)
  have hQD := (le_add_of_nonneg_right hlt).trans hD
  have hYD : (√(t / Q) + t / L) * |y| ≤ D := le_add_of_nonneg_left (by positivity)
  have hlog : log (t * Q ^ 2) ≤ 2 * D := by
    rw [log_mul ht'.ne' (by positivity), log_pow, Nat.cast_ofNat]
    linarith [log_le_self hQ'.le]
  have hs : √|y| * log (t * Q ^ 2) ≤ 4 * D := by
    refine (sqrt_log_le ht hQ y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold D
    gcongr
    · exact le_add_of_nonneg_right hlt
    · exact le_add_of_nonneg_right (by positivity)
  have h₁ : B * log (t * Q ^ 2) ≤ (2 * d + 4 * f) * D := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hlog hd, mul_le_mul_of_nonneg_left hs hf]
  have h₂ : B ^ 2 * (t / L) ≤ 2 * (d ^ 2 + f ^ 2) * D := by
    have hy : t / L * |y| ≤ D :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sqrt_nonneg _)) (abs_nonneg _)).trans hYD
    have hr := hratio.trans (hQ.trans hQD)
    refine (mul_le_mul_of_nonneg_right add_sq_le (by positivity : 0 ≤ t / L)).trans ?_
    rw [mul_pow, sq_sqrt (abs_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg d),
      mul_le_mul_of_nonneg_left hy (sq_nonneg f)]
  have hp : 0 ≤ D := hQ'.le.trans hQD
  rw [mul_assoc b, mul_assoc c, mul_assoc C, ← mul_add]
  change _ ≤ C * D
  unfold C
  linarith only [hp, mul_le_mul_of_nonneg_left hQD ha, mul_le_mul_of_nonneg_left h₁ hb,
    mul_le_mul_of_nonneg_left h₂ hc]

end PhyslibColdAtoms.Mixtures.Contact
