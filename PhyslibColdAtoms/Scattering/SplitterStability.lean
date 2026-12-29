/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SquareLoss

/-!
# A Bell score with errors on both splitters and detector loss

## Overview

In the sum of squares for the deficit below the Tsirelson bound, keep
the actual deficit of the reference measurement. The two deviations on
Bob's side undergo an orthogonal change of coordinates, so the sum of
their squared lengths is unchanged. This permits a useful estimate even
when the two incident branches are imperfectly matched.

## Key results

* `vectorCHSH_perturbation` controls the new deficit by the old one and
  the sum of the four squared vector errors.
* `lossyCHSH_lower` permits an error of 0.02 in each signed vector per
  unit input norm, with 85% efficiency and a score of +1 for every miss.

## Hypotheses

The four signed vectors and their references have the length of the
input. Each local setting has a single vector independent of the other
station's choice. For the lossy bound the first reference setting on
each side has zero expectation. Losses are independent of the outcomes
and of each other.
-/

namespace PhyslibColdAtoms.Scattering

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
private lemma sum_cost (x y : V) :
    ‖x + y‖ ^ 2 ≤ 5/4 * ‖x‖ ^ 2 + 5 * ‖y‖ ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
    sq_nonneg (‖x‖ - 4 * ‖y‖)]

omit [InnerProductSpace ℝ V] in
private lemma diff_cost (x y : V) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2,
    sq_nonneg (‖x‖ - ‖y‖)]

private lemma residual_cost (x y z t : V) :
    ‖x - (√2)⁻¹ • (z + t)‖ ^ 2 + ‖y - (√2)⁻¹ • (z - t)‖ ^ 2 ≤
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖t‖ ^ 2) := by
  have h := add_le_add (diff_cost x ((√2)⁻¹ • (z + t))) (diff_cost y ((√2)⁻¹ • (z - t)))
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_add_sq_real, norm_sub_sq_real] at h ⊢
  linarith only [h]

/-- A quantitative perturbation inequality for four local observables
with the same squared norm `T`. It does not require a maximising reference. -/
theorem vectorCHSH_perturbation {T : ℝ} {a b c d x y z t : V}
    (ha : ‖a‖ ^ 2 = T) (hb : ‖b‖ ^ 2 = T) (hc : ‖c‖ ^ 2 = T) (hd : ‖d‖ ^ 2 = T)
    (hx : ‖x‖ ^ 2 = T) (hy : ‖y‖ ^ 2 = T) (hz : ‖z‖ ^ 2 = T) (ht : ‖t‖ ^ 2 = T) :
    √2 * (2 * √2 * T - vectorCHSH x y z t) ≤
      5/4 * (√2 * (2 * √2 * T - vectorCHSH a b c d)) +
      10 * (‖x - a‖ ^ 2 + ‖y - b‖ ^ 2 + ‖z - c‖ ^ 2 + ‖t - d‖ ^ 2) := by
  have h₁ := sum_cost (a - (√2)⁻¹ • (c + d)) (x - a - (√2)⁻¹ • (z - c + (t - d)))
  have h₂ := sum_cost (b - (√2)⁻¹ • (c - d)) (y - b - (√2)⁻¹ • (z - c - (t - d)))
  rw [show a - (√2)⁻¹ • (c + d) + (x - a - (√2)⁻¹ • (z - c + (t - d))) =
    x - (√2)⁻¹ • (z + t) by module] at h₁
  rw [show b - (√2)⁻¹ • (c - d) + (y - b - (√2)⁻¹ • (z - c - (t - d))) =
    y - (√2)⁻¹ • (z - t) by module] at h₂
  rw [vectorCHSH_identity, vectorCHSH_identity]
  simp only [vectorLoss, ha, hb, hc, hd, hx, hy, hz, ht, sub_self, add_zero]
  linarith only [h₁, h₂, residual_cost (x - a) (y - b) (z - c) (t - d)]

private lemma marginal_cost {T : ℝ} {f a x : V} (hf : ‖f‖ ^ 2 = T)
    (ha : ⟪a, f⟫_ℝ = 0) (h : ‖x - a‖ ≤ 0.02 * √T) : -(0.02 * T) ≤ ⟪x, f⟫_ℝ := by
  have hh := (abs_real_inner_le_norm (x - a) f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg f))
  rw [inner_sub_left, ha, sub_zero, ← hf, Real.sqrt_sq (norm_nonneg _), mul_assoc, ← sq] at hh
  rw [← hf]
  exact (abs_le.mp hh).1

/-- The four-setting score including the single and double misses. The
parameter `D` bounds the squared mismatch between the paired branches.
All scores are weighted by the input norm squared `T`. -/
theorem lossyCHSH_lower {T D : ℝ} {f a b c d x y z t : V}
    (hf : ‖f‖ ^ 2 = T) (hD : 0 ≤ D)
    (ha : ‖a‖ ^ 2 = T) (hb : ‖b‖ ^ 2 = T) (hc : ‖c‖ ^ 2 = T) (hd : ‖d‖ ^ 2 = T)
    (hx : ‖x‖ ^ 2 = T) (hy : ‖y‖ ^ 2 = T) (hz : ‖z‖ ^ 2 = T) (ht : ‖t‖ ^ 2 = T)
    (h₁ : ‖x - a‖ ≤ 0.02 * √T) (h₂ : ‖y - b‖ ≤ 0.02 * √T)
    (h₃ : ‖z - c‖ ≤ 0.02 * √T) (h₄ : ‖t - d‖ ≤ 0.02 * √T)
    (ma : ⟪a, f⟫_ℝ = 0) (mc : ⟪c, f⟫_ℝ = 0)
    (ideal : vectorCHSH a b c d = 2 * √2 * (T - D)) :
    2.0698 * T - 2.555 * D ≤
      (17/20 : ℝ) ^ 2 * vectorCHSH x y z t +
      2 * (17/20) * (3/20) * (⟪x, f⟫_ℝ + ⟪z, f⟫_ℝ) + 2 * (3/20) ^ 2 * T := by
  have hT : 0 ≤ T := hf ▸ sq_nonneg _
  have hsq {v : V} (h : ‖v‖ ≤ 0.02 * √T) : ‖v‖ ^ 2 ≤ 0.0004 * T := by
    have he := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt hT] at he
    linarith only [he]
  have h := vectorCHSH_perturbation ha hb hc hd hx hy hz ht
  rw [ideal] at h
  have hh : √2 * vectorCHSH x y z t ≥ 3.984 * T - 5 * D := by
    linarith only [h, hsq h₁, hsq h₂, hsq h₃, hsq h₄,
      congrArg (fun r : ℝ => r * T) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)),
      congrArg (fun r : ℝ => r * D) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
  have hl : 1.41421 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hu : √2 ≤ 1.41422 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg 2)
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hq
  linarith only [hq, mul_le_mul_of_nonneg_right hl hT, mul_le_mul_of_nonneg_right hu hD,
    marginal_cost hf ma h₁, marginal_cost hf mc h₃, hT, hD]

end PhyslibColdAtoms.Scattering
