/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedBell
import PhyslibColdAtoms.Scattering.SquareLoss

/-!
# `S` from mean counts and four vectors

## Overview

In each trial the correlation of the counts is almost the scalar product of two vectors, one for each atom and its laser phase. When `S` of these vectors is near `2√2` in each trial, so is `S` of the mean counts. This holds for
any distribution of the trials, because near the maximum each correlation has the right sign, so that lost pairs only help.

## Key results

* `mean_chsh_gt` : **`S` of the mean counts** from vectors in each trial.

## Hypotheses

The same distribution of the trials for all settings, and counts that have a mean.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell
open scoped InnerProductSpace

/-- A correlation of the counts is at least the one for all pairs, when it has the right sign. -/
lemma div_counts_ge {c m T' : ℝ} (hc : 0 ≤ c) (hcm : c ≤ m) (hm : m ≤ T') : c / T' ≤ c / m := by
  rcases hc.eq_or_lt with h | h
  · rw [← h]; simp
  · exact div_le_div_of_nonneg_left hc (h.trans_le hcm) hm

/-- **`S` of the mean counts.** `N φ₁ φ₂ ω i j` are the counts for the laser phases `φ₁`, `φ₂` in the trial `ω`, at most `T'` in all, and `T'` is close to `T`. `u φ₁ ω` and `v φ₂ ω` are vectors, one for each atom. -/
theorem mean_chsh_gt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {N : ℝ → ℝ → Ω → Fin 2 → Fin 2 → ℝ}
    {T T' δ : ℝ} (T0 : 0 < T) (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 5) (T1 : 0 < T') (hT : T' ≤ (1 + δ / 100) * T) (N0 : ∀ φ₁ φ₂ ω i j, 0 ≤ N φ₁ φ₂ ω i j)
    (tot : ∀ φ₁ φ₂ ω, N φ₁ φ₂ ω 0 0 + N φ₁ φ₂ ω 0 1 + N φ₁ φ₂ ω 1 0 + N φ₁ φ₂ ω 1 1 ≤ T') (meas : ∀ φ₁ φ₂ i j, AEStronglyMeasurable (fun ω => N φ₁ φ₂ ω i j) ν)
    {a₀ a₁ b₀ b₁ : ℝ} {u v : ℝ → Ω → V} (nu : ∀ φ ω, ‖u φ ω‖ ^ 2 ≤ T') (nv : ∀ φ ω, ‖v φ ω‖ ^ 2 ≤ T')
    (near : ∀ φ₁ ∈ ({a₀, a₁} : Set ℝ), ∀ φ₂ ∈ ({b₀, b₁} : Set ℝ), ∀ ω, |corr (N φ₁ φ₂ ω) - ⟪u φ₁ ω, v φ₂ ω⟫_ℝ| ≤ δ / 48 * T)
    (best : ∀ ω, (2 * √2 - 7 / 8 * δ) * T ≤ vectorCHSH (u a₀ ω) (u a₁ ω) (v b₀ ω) (v b₁ ω)) :
    2 * √2 - δ < countCHSH (fun φ₁ φ₂ i j => ∫ ω, N φ₁ φ₂ ω i j ∂ν) a₀ a₁ b₀ b₁ := by
  have b2 : 1414 / 1000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have b2' : √2 ≤ 1415 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b3 : √3 ≤ 17321 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have δT : 0 < δ * T := mul_pos δ0 T0
  have δT' : δ * T ≤ 1 / 5 * T := mul_le_mul_of_nonneg_right δ1 T0.le
  have int : ∀ φ₁ φ₂ i j, Integrable (fun ω => N φ₁ φ₂ ω i j) ν := fun φ₁ φ₂ i j => by
    refine Integrable.of_bound (meas φ₁ φ₂ i j) T' (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (N0 _ _ _ _ _)]
    have t := tot φ₁ φ₂ ω
    have n := N0 φ₁ φ₂ ω
    have n1 := n 0 0; have n2 := n 0 1; have n3 := n 1 0; have n4 := n 1 1
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one] <;> linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ → ℝ, m = fun φ₁ φ₂ => (∫ ω, N φ₁ φ₂ ω 0 0 ∂ν) + (∫ ω, N φ₁ φ₂ ω 0 1 ∂ν) + (∫ ω, N φ₁ φ₂ ω 1 0 ∂ν) + ∫ ω, N φ₁ φ₂ ω 1 1 ∂ν := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ → ℝ, c = fun φ₁ φ₂ => ∫ ω, corr (N φ₁ φ₂ ω) ∂ν := ⟨_, rfl⟩
  have ic : ∀ φ₁ φ₂, Integrable (fun ω => corr (N φ₁ φ₂ ω)) ν := fun φ₁ φ₂ => (((int _ _ _ _).add (int _ _ _ _)).sub (int _ _ _ _)).sub (int _ _ _ _)
  have ec : ∀ φ₁ φ₂, corr (fun i j => ∫ ω, N φ₁ φ₂ ω i j ∂ν) = c φ₁ φ₂ := fun φ₁ φ₂ => by
    rw [hc]
    simp only [corr]
    have i := int φ₁ φ₂
    exact ((integral_sub (((i 0 0).add (i 1 1)).sub (i 0 1)) (i 1 0)).trans (congrArg₂ (· - ·) ((integral_sub ((i 0 0).add (i 1 1)) (i 0 1)).trans (congrArg₂ (· - ·) (integral_add (i 0 0) (i 1 1)) rfl)) rfl)).symm
  have n0 : ∀ φ₁ φ₂ i j, 0 ≤ ∫ ω, N φ₁ φ₂ ω i j ∂ν := fun φ₁ φ₂ i j => integral_nonneg fun ω => N0 _ _ _ _ _
  have mT : ∀ φ₁ φ₂, m φ₁ φ₂ ≤ T' := fun φ₁ φ₂ => by
    have i := int φ₁ φ₂
    have e : m φ₁ φ₂ = ∫ ω, (N φ₁ φ₂ ω 0 0 + N φ₁ φ₂ ω 0 1 + N φ₁ φ₂ ω 1 0 + N φ₁ φ₂ ω 1 1) ∂ν := by
      rw [hm]
      exact ((integral_add (((i 0 0).add (i 0 1)).add (i 1 0)) (i 1 1)).trans (congrArg₂ (· + ·) ((integral_add ((i 0 0).add (i 0 1)) (i 1 0)).trans (congrArg₂ (· + ·) (integral_add (i 0 0) (i 0 1)) rfl)) rfl)).symm
    rw [e]
    refine (integral_mono ((((i 0 0).add (i 0 1)).add (i 1 0)).add (i 1 1)) (integrable_const T') fun ω => tot φ₁ φ₂ ω).trans_eq ?_
    simp
  have cm : ∀ φ₁ φ₂, |c φ₁ φ₂| ≤ m φ₁ φ₂ := fun φ₁ φ₂ => by
    rw [← ec, hm]
    have h1 := n0 φ₁ φ₂ 0 0; have h2 := n0 φ₁ φ₂ 0 1; have h3 := n0 φ₁ φ₂ 1 0; have h4 := n0 φ₁ φ₂ 1 1
    simp only [corr]
    rw [abs_le]; constructor <;> linarith
  -- each trial
  have a0 : a₀ ∈ ({a₀, a₁} : Set ℝ) := .inl rfl
  have a1 : a₁ ∈ ({a₀, a₁} : Set ℝ) := .inr rfl
  have b0 : b₀ ∈ ({b₀, b₁} : Set ℝ) := .inl rfl
  have b1 : b₁ ∈ ({b₀, b₁} : Set ℝ) := .inr rfl
  have signs := fun ω => signs_of_vectorCHSH (c := δ / 48 * T) (nu a₀ ω) (nu a₁ ω) (nv b₀ ω) (nv b₁ ω) (by
    have h1 := best ω
    have h2 : 3 * √3 / 2 * T' ≤ 25982 / 10000 * ((1 + δ / 100) * T) := mul_le_mul (by linarith) hT T1.le (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right b2 T0.le
    linarith)
  have ge : ∀ {φ₁ φ₂}, (∀ ω, 0 ≤ corr (N φ₁ φ₂ ω)) → c φ₁ φ₂ / T' ≤ c φ₁ φ₂ / m φ₁ φ₂ := fun {φ₁ φ₂} h => by
    have h0 : 0 ≤ c φ₁ φ₂ := by rw [hc]; exact integral_nonneg h
    exact div_counts_ge h0 ((le_abs_self _).trans (cm _ _)) (mT _ _)
  have g1 := ge fun ω => by linarith [(abs_le.1 (near a₀ a0 b₀ b0 ω)).1, (signs ω).1]
  have g2 := ge fun ω => by linarith [(abs_le.1 (near a₀ a0 b₁ b1 ω)).1, (signs ω).2.1]
  have g3 := ge fun ω => by linarith [(abs_le.1 (near a₁ a1 b₀ b0 ω)).1, (signs ω).2.2.1]
  have g4 : -c a₁ b₁ / T' ≤ -c a₁ b₁ / m a₁ b₁ := by
    have h0 : 0 ≤ -c a₁ b₁ := by
      rw [hc, ← integral_neg]
      exact integral_nonneg fun ω => by simp only [Pi.zero_apply]; linarith [(abs_le.1 (near a₁ a1 b₁ b1 ω)).2, (signs ω).2.2.2]
    exact div_counts_ge h0 ((neg_le_abs _).trans (cm _ _)) (mT _ _)
  have total : (2 * √2 - 7 / 8 * δ - δ / 12) * T ≤ c a₀ b₀ + c a₀ b₁ + c a₁ b₀ - c a₁ b₁ := by
    have e : c a₀ b₀ + c a₀ b₁ + c a₁ b₀ - c a₁ b₁ = ∫ ω, (corr (N a₀ b₀ ω) + corr (N a₀ b₁ ω) + corr (N a₁ b₀ ω) - corr (N a₁ b₁ ω)) ∂ν := by
      rw [hc]
      exact ((integral_sub (((ic _ _).add (ic _ _)).add (ic _ _)) (ic _ _)).trans (congrArg₂ (· - ·) ((integral_add ((ic _ _).add (ic _ _)) (ic _ _)).trans
        (congrArg₂ (· + ·) (integral_add (ic _ _) (ic _ _)) rfl)) rfl)).symm
    rw [e]
    refine le_trans (le_of_eq (by simp)) (integral_mono (integrable_const ((2 * √2 - 7 / 8 * δ - δ / 12) * T)) (((((ic _ _).add (ic _ _)).add (ic _ _)).sub (ic _ _))) fun ω => ?_)
    have h := best ω
    rw [vectorCHSH] at h
    have h1 := (abs_le.1 (near a₀ a0 b₀ b0 ω)).1
    have h2 := (abs_le.1 (near a₀ a0 b₁ b1 ω)).1
    have h3 := (abs_le.1 (near a₁ a1 b₀ b0 ω)).1
    have h4 := (abs_le.1 (near a₁ a1 b₁ b1 ω)).2
    beta_reduce
    linarith
  have S : (c a₀ b₀ + c a₀ b₁ + c a₁ b₀ - c a₁ b₁) / T' ≤ countCHSH (fun φ₁ φ₂ i j => ∫ ω, N φ₁ φ₂ ω i j ∂ν) a₀ a₁ b₀ b₁ := by
    have e : countCHSH (fun φ₁ φ₂ i j => ∫ ω, N φ₁ φ₂ ω i j ∂ν) a₀ a₁ b₀ b₁ = c a₀ b₀ / m a₀ b₀ + c a₀ b₁ / m a₀ b₁ + c a₁ b₀ / m a₁ b₀ - c a₁ b₁ / m a₁ b₁ := by
      simp only [countCHSH, bellS, ec, hm]
    rw [e]
    rw [neg_div, neg_div] at g4
    rw [sub_div, add_div, add_div]
    linarith
  refine lt_of_lt_of_le ?_ S
  rw [lt_div_iff₀ T1]
  refine lt_of_lt_of_le ?_ total
  have p : 0 ≤ 2 * √2 - δ := by linarith
  refine (mul_le_mul_of_nonneg_left hT p).trans_lt ?_
  have q := mul_le_mul_of_nonneg_right b2' δT.le
  have q' : 0 ≤ δ * δ * T := by positivity
  linarith

end PhyslibColdAtoms.Scattering
