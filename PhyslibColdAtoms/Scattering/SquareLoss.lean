/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderMotion

/-!
# Near its maximum, `S` loses only the square of an error

## Overview

`S` of a pair of atoms is `⟪u₀, v₀⟫ + ⟪u₀, v₁⟫ + ⟪u₁, v₀⟫ - ⟪u₁, v₁⟫` for four vectors: `u₀` and `u₁` belong to the two settings of the first atom, `v₀` and `v₁` to those of the second one. That each vector
belongs to a setting of one atom alone is what makes `S` lose only the square of an error, because `2√2 - S` is a sum of squares (Tsirelson's identity).

## Key results

* `vectorCHSH_identity` : **`√2 (2√2 T - S)` is a sum of squares** and of what the four vectors lack in length.
* `inner_ge_of_vectorCHSH` : when `S` is near its maximum, each of the four correlations has the right sign.
* `vectorCHSH_loss_le` : **vectors that are off by at most `d` lose at most of the order `d²`.**

## Hypotheses

Any real inner product space.
-/

namespace PhyslibColdAtoms.Scattering

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `S` for four vectors, two for each atom. -/
noncomputable def vectorCHSH (u₀ u₁ v₀ v₁ : V) : ℝ := ⟪u₀, v₀⟫_ℝ + ⟪u₀, v₁⟫_ℝ + ⟪u₁, v₀⟫_ℝ - ⟪u₁, v₁⟫_ℝ

/-- What the four vectors lack in length, and how far they are from the best directions. -/
noncomputable def vectorLoss (T : ℝ) (u₀ u₁ v₀ v₁ : V) : ℝ :=
  ‖u₀ - (√2)⁻¹ • (v₀ + v₁)‖ ^ 2 + ‖u₁ - (√2)⁻¹ • (v₀ - v₁)‖ ^ 2 + ((T - ‖u₀‖ ^ 2) + (T - ‖u₁‖ ^ 2) + (T - ‖v₀‖ ^ 2) + (T - ‖v₁‖ ^ 2))

/-- **`S` lacks a sum of squares** to its maximum. -/
theorem vectorCHSH_identity (T : ℝ) (u₀ u₁ v₀ v₁ : V) : √2 * (2 * √2 * T - vectorCHSH u₀ u₁ v₀ v₁) = vectorLoss T u₀ u₁ v₀ v₁ := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : (√2)⁻¹ = √2 / 2 := by field_simp; linarith
  have h4 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sq, h2]; norm_num
  unfold vectorLoss vectorCHSH
  rw [h3, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, h4, norm_add_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right,
    inner_add_right, inner_sub_right]
  linear_combination 2 * T * h2

/-- When `S` is near its maximum, `⟪u₀, v₀⟫` is positive. It can be zero only up to `S = (3√3/2) T`. -/
theorem inner_ge_of_vectorCHSH {T : ℝ} {u₀ u₁ v₀ v₁ : V} (h₁ : ‖u₀‖ ^ 2 ≤ T) (h₂ : ‖u₁‖ ^ 2 ≤ T) (h₃ : ‖v₀‖ ^ 2 ≤ T) (h₄ : ‖v₁‖ ^ 2 ≤ T) :
    2 * (vectorCHSH u₀ u₁ v₀ v₁ - 3 * √3 / 2 * T) ≤ ⟪u₀, v₀⟫_ℝ := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have a := sq_nonneg ‖(√3 : ℝ) • u₀ - (2 : ℝ) • v₁ - v₀‖
  have b := sq_nonneg ‖v₁ - v₀ + (√3 : ℝ) • u₁‖
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq √3, h3, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_right] at a
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq √3, h3, inner_sub_left, inner_smul_right, inner_smul_right] at b
  simp only [RCLike.conj_to_real] at a
  rw [real_inner_comm v₀ v₁] at a
  rw [real_inner_comm v₀ v₁, real_inner_comm u₁ v₁, real_inner_comm u₁ v₀] at b
  unfold vectorCHSH
  have a' := mul_nonneg r0.le a
  have b' := mul_nonneg r0.le b
  have k1 := mul_le_mul_of_nonneg_left h₁ r0.le
  have k2 := mul_le_mul_of_nonneg_left h₂ r0.le
  have k3 := mul_le_mul_of_nonneg_left h₃ r0.le
  have k4 := mul_le_mul_of_nonneg_left h₄ r0.le
  nlinarith

/-- **Vectors that are off by at most `d` lose at most of the order `d²`.** `g₀`, `g₁`, `h₀`, `h₁` reach almost the maximum, and `u₀`, `u₁`, `v₀`, `v₁` are near them, up to `2 Z √T` and what the first four lack in
length. The loss is at most `7δ/8` for `Z² ≤ δ/48`, so it is of the second order in `Z`. -/
theorem vectorCHSH_loss_le {T Z δ η : ℝ} (T0 : 0 ≤ T) (Z0 : 0 ≤ Z) (hZ : Z ^ 2 ≤ δ / 48) (hη : η ≤ δ / 5000) {g₀ g₁ h₀ h₁ u₀ u₁ v₀ v₁ : V}
    (best : (2 * √2 - η) * T ≤ vectorCHSH g₀ g₁ h₀ h₁) (n₁ : ‖g₀‖ ^ 2 ≤ T) (n₂ : ‖g₁‖ ^ 2 ≤ T) (n₃ : ‖h₀‖ ^ 2 ≤ T) (n₄ : ‖h₁‖ ^ 2 ≤ T)
    (c₁ : ‖u₀ - g₀‖ ≤ √(T - ‖g₀‖ ^ 2) + 2 * Z * √T) (c₂ : ‖u₁ - g₁‖ ≤ √(T - ‖g₁‖ ^ 2) + 2 * Z * √T)
    (c₃ : ‖v₀ - h₀‖ ≤ √(T - ‖h₀‖ ^ 2) + 2 * Z * √T) (c₄ : ‖v₁ - h₁‖ ≤ √(T - ‖h₁‖ ^ 2) + 2 * Z * √T)
    (l₁ : T - ‖u₀‖ ^ 2 ≤ Z ^ 2 * T) (l₂ : T - ‖u₁‖ ^ 2 ≤ Z ^ 2 * T) (l₃ : T - ‖v₀‖ ^ 2 ≤ Z ^ 2 * T) (l₄ : T - ‖v₁‖ ^ 2 ≤ Z ^ 2 * T) :
    (2 * √2 - 7 / 8 * δ) * T ≤ vectorCHSH u₀ u₁ v₀ v₁ := by
  have r0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have b1 : √2 ≤ 1415 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b2 : 1414 / 1000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  -- the best vectors
  have I := vectorCHSH_identity T g₀ g₁ h₀ h₁
  have L : vectorLoss T g₀ g₁ h₀ h₁ ≤ √2 * (η * T) := by rw [← I]; exact mul_le_mul_of_nonneg_left (by linarith) r0.le
  have η0 : 0 ≤ √2 * (η * T) := le_trans (by unfold vectorLoss; have := sq_nonneg ‖g₀ - (√2)⁻¹ • (h₀ + h₁)‖; have := sq_nonneg ‖g₁ - (√2)⁻¹ • (h₀ - h₁)‖; linarith) L
  obtain ⟨r, hr⟩ : ∃ r, r = √(√2 * (η * T)) := ⟨_, rfl⟩
  have rr : r ^ 2 = √2 * (η * T) := by rw [hr]; exact Real.sq_sqrt η0
  have r0' : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  unfold vectorLoss at L
  have p1 := sq_nonneg ‖g₀ - (√2)⁻¹ • (h₀ + h₁)‖
  have p2 := sq_nonneg ‖g₁ - (√2)⁻¹ • (h₀ - h₁)‖
  have m1 : ‖g₀ - (√2)⁻¹ • (h₀ + h₁)‖ ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
  have m2 : ‖g₁ - (√2)⁻¹ • (h₀ - h₁)‖ ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
  have q1 : √(T - ‖g₀‖ ^ 2) ≤ r := by rw [hr]; exact Real.sqrt_le_sqrt (by linarith)
  have q2 : √(T - ‖g₁‖ ^ 2) ≤ r := by rw [hr]; exact Real.sqrt_le_sqrt (by linarith)
  have q3 : √(T - ‖h₀‖ ^ 2) ≤ r := by rw [hr]; exact Real.sqrt_le_sqrt (by linarith)
  have q4 : √(T - ‖h₁‖ ^ 2) ≤ r := by rw [hr]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨e, he⟩ : ∃ e, e = r + 2 * Z * √T := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  -- the vectors near them
  have two : ∀ {x y : V}, ‖x‖ ≤ e → ‖y‖ ≤ e → ‖(√2)⁻¹ • (x + y)‖ ≤ √2 * e := fun {x y} hx hy => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0, ← mul_assoc, h2]
    exact (norm_add_le _ _).trans (by linarith)
  have k1 : ‖u₀ - (√2)⁻¹ • (v₀ + v₁)‖ ≤ r + e + √2 * e := by
    have : u₀ - (√2)⁻¹ • (v₀ + v₁) = (g₀ - (√2)⁻¹ • (h₀ + h₁)) + (u₀ - g₀) - (√2)⁻¹ • ((v₀ - h₀) + (v₁ - h₁)) := by simp only [smul_add, smul_sub]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add m1 (by linarith))) (two (by linarith) (by linarith)))
  have k2 : ‖u₁ - (√2)⁻¹ • (v₀ - v₁)‖ ≤ r + e + √2 * e := by
    have : u₁ - (√2)⁻¹ • (v₀ - v₁) = (g₁ - (√2)⁻¹ • (h₀ - h₁)) + (u₁ - g₁) - (√2)⁻¹ • ((v₀ - h₀) + -(v₁ - h₁)) := by simp only [smul_add, smul_sub, smul_neg]; abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add m2 (by linarith))) (two (by linarith) (by rw [norm_neg]; linarith)))
  have s1 := pow_le_pow_left₀ (norm_nonneg _) k1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) k2 2
  -- the numbers
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * Z * √T := ⟨_, rfl⟩
  have yy : y ^ 2 = 4 * (Z ^ 2 * T) := by rw [hy, mul_pow, mul_pow, Real.sq_sqrt T0]; ring
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have num : (r + e + √2 * e) ^ 2 ≤ 11 * 11.7 * r ^ 2 + 1.1 * 5.84 * y ^ 2 := by
    have e1 : r + e + √2 * e = (2 + √2) * r + (1 + √2) * y := by rw [he, ← hy]; ring
    have a1 : (2 + √2) ^ 2 ≤ 11.7 := by rw [show (2 + √2) ^ 2 = 4 + 4 * √2 + √2 * √2 by ring, h2]; linarith
    have a2 : (1 + √2) ^ 2 ≤ 5.84 := by rw [show (1 + √2) ^ 2 = 1 + 2 * √2 + √2 * √2 by ring, h2]; linarith
    have a3 := sq_nonneg (10 * ((2 + √2) * r) - (1 + √2) * y)
    have a4 := mul_le_mul_of_nonneg_right a1 (sq_nonneg r)
    have a5 := mul_le_mul_of_nonneg_right a2 (sq_nonneg y)
    rw [e1]
    have a6 : ((2 + √2) * r + (1 + √2) * y) ^ 2 ≤ 11 * ((2 + √2) ^ 2 * r ^ 2) + 1.1 * ((1 + √2) ^ 2 * y ^ 2) := by linarith
    linarith
  have I' := vectorCHSH_identity T u₀ u₁ v₀ v₁
  have ZT : Z ^ 2 * T ≤ δ / 48 * T := mul_le_mul_of_nonneg_right hZ T0
  have ηT : η * T ≤ δ / 5000 * T := mul_le_mul_of_nonneg_right hη T0
  have δT : 0 ≤ δ * T := by have := mul_nonneg (sq_nonneg Z) T0; linarith
  have fin : √2 * (2 * √2 * T - vectorCHSH u₀ u₁ v₀ v₁) ≤ √2 * (7 / 8 * δ * T) := by
    rw [I', vectorLoss]
    have z1 : r ^ 2 ≤ 1415 / 1000 * (δ / 5000 * T) := by
      rw [rr]; exact (mul_le_mul_of_nonneg_left ηT r0.le).trans (mul_le_mul_of_nonneg_right b1 (by linarith))
    have z2 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ 7 / 8 * δ * T by linarith)
    rw [yy] at num
    linarith
  have := le_of_mul_le_mul_left fin r0
  linarith

/-- Near the maximum all four correlations have the right sign. -/
lemma signs_of_vectorCHSH {T c : ℝ} {u₀ u₁ v₀ v₁ : V} (h₁ : ‖u₀‖ ^ 2 ≤ T) (h₂ : ‖u₁‖ ^ 2 ≤ T) (h₃ : ‖v₀‖ ^ 2 ≤ T) (h₄ : ‖v₁‖ ^ 2 ≤ T) (h : c ≤ 2 * (vectorCHSH u₀ u₁ v₀ v₁ - 3 * √3 / 2 * T)) :
    c ≤ ⟪u₀, v₀⟫_ℝ ∧ c ≤ ⟪u₀, v₁⟫_ℝ ∧ c ≤ ⟪u₁, v₀⟫_ℝ ∧ c ≤ -⟪u₁, v₁⟫_ℝ := by
  refine ⟨h.trans (inner_ge_of_vectorCHSH h₁ h₂ h₃ h₄), ?_, ?_, ?_⟩
  · refine h.trans (le_trans (le_of_eq ?_) (inner_ge_of_vectorCHSH (u₀ := u₀) (u₁ := -u₁) (v₀ := v₁) (v₁ := v₀) h₁ (by rwa [norm_neg]) h₄ h₃))
    simp only [vectorCHSH, inner_neg_left]; ring
  · refine h.trans (le_trans (le_of_eq ?_) (inner_ge_of_vectorCHSH (u₀ := u₁) (u₁ := u₀) (v₀ := v₀) (v₁ := -v₁) h₂ h₁ h₃ (by rwa [norm_neg])))
    simp only [vectorCHSH, inner_neg_right]; ring
  · refine h.trans (le_trans (le_of_eq ?_) ((inner_ge_of_vectorCHSH (u₀ := u₁) (u₁ := -u₀) (v₀ := -v₁) (v₁ := v₀) h₂ (by rwa [norm_neg]) (by rwa [norm_neg]) h₃).trans_eq (inner_neg_right _ _)))
    simp only [vectorCHSH, inner_neg_left, inner_neg_right]; ring

end PhyslibColdAtoms.Scattering
