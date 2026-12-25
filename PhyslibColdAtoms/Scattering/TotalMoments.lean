/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PhyslibColdAtoms.Scattering.TwoGaussianBell

/-!
# How far the total momentum of two Gaussian atoms spreads

## Overview

The Doppler shifts of two atoms depend on their total momentum `P` along the momentum `ħq` that the laser gives. Here are the
mean square and the mean fourth power of `q·(P - P₀)`, in the beam and in the scattered atoms.

## Key results

* `gaussian_moments` : the first four moments of `q·Q` with the weight `e^{-b|Q|²}`.
* `totalSpread` : the bound `X = 1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²` with `a = s₁²μ₁² + s₂²μ₂²`.
* `integral_moment_beam`, `integral_moment_scattered` : **the mean of `(q·(P - P₀))²` is at most `|q|²X` and that of the fourth power
  at most `3|q|⁴X²`**, for the atoms of the beam in one direction and for the scattered atoms.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## A. Moments of a Gaussian -/

section Moments

variable {b : ℝ} (hb : 0 < b) (q : Space3)
include hb

lemma integrable_pow_mul_exp (n : ℕ) : Integrable fun Q : Space3 => inner ℝ q Q ^ n * Real.exp (-(b * ‖Q‖ ^ 2)) := by
  have h0 := integrable_exp_sq (half_pos hb) (0 : Space3)
  simp only [sub_zero] at h0
  refine (h0.const_mul (‖q‖ ^ n * (n.factorial * Real.exp (1 / (2 * b))))).mono'
    (by fun_prop) (ae_of_all _ fun Q => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q Q) n
  rw [mul_pow] at h1
  have h2 : ‖Q‖ ^ n ≤ n.factorial * Real.exp ‖Q‖ := by
    have := Real.pow_div_factorial_le_exp ‖Q‖ (norm_nonneg _) n
    rwa [div_le_iff₀' (by positivity)] at this
  have h3 : Real.exp ‖Q‖ * Real.exp (-(b * ‖Q‖ ^ 2)) ≤ Real.exp (1 / (2 * b)) * Real.exp (-(b / 2 * ‖Q‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ (b * ‖Q‖ - 1) ^ 2 / (2 * b) := by positivity
    have e : (b * ‖Q‖ - 1) ^ 2 / (2 * b) = b / 2 * ‖Q‖ ^ 2 - ‖Q‖ + 1 / (2 * b) := by field_simp; ring
    linarith
  calc |inner ℝ q Q| ^ n * Real.exp (-(b * ‖Q‖ ^ 2)) ≤ ‖q‖ ^ n * (n.factorial * Real.exp ‖Q‖) * Real.exp (-(b * ‖Q‖ ^ 2)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ‖q‖ ^ n * n.factorial * (Real.exp ‖Q‖ * Real.exp (-(b * ‖Q‖ ^ 2))) := by ring
    _ ≤ ‖q‖ ^ n * n.factorial * (Real.exp (1 / (2 * b)) * Real.exp (-(b / 2 * ‖Q‖ ^ 2))) := by gcongr
    _ = _ := by ring

/-- Each moment from the one two below. -/
lemma moment_step (n : ℕ) : 2 * b * ∫ Q : Space3, inner ℝ q Q ^ (n + 1) * Real.exp (-(b * ‖Q‖ ^ 2)) =
    n * ‖q‖ ^ 2 * ∫ Q : Space3, inner ℝ q Q ^ (n - 1) * Real.exp (-(b * ‖Q‖ ^ 2)) := by
  have d1 : ∀ Q : Space3, HasFDerivAt (fun Q : Space3 => inner ℝ q Q ^ n) ((n * inner ℝ q Q ^ (n - 1)) • innerSL ℝ q) Q := fun Q => by
    simpa using ((innerSL ℝ q).hasFDerivAt (x := Q)).pow n
  have d2 : ∀ Q : Space3, HasFDerivAt (fun Q : Space3 => Real.exp (-(b * ‖Q‖ ^ 2)))
      (Real.exp (-(b * ‖Q‖ ^ 2)) • (-(b • ((2 : ℕ) • innerSL ℝ Q)))) Q := fun Q =>
    (((hasStrictFDerivAt_norm_sq Q).hasFDerivAt.const_mul b).neg).exp
  have e1 : ∀ Q : Space3, fderiv ℝ (fun Q : Space3 => inner ℝ q Q ^ n) Q q = n * inner ℝ q Q ^ (n - 1) * ‖q‖ ^ 2 := fun Q => by
    rw [(d1 Q).fderiv]; simp
  have e2 : ∀ Q : Space3, fderiv ℝ (fun Q : Space3 => Real.exp (-(b * ‖Q‖ ^ 2))) Q q =
      -(2 * b) * (inner ℝ q Q * Real.exp (-(b * ‖Q‖ ^ 2))) := fun Q => by
    rw [(d2 Q).fderiv]; simp [real_inner_comm]; ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space3)) (𝕜 := ℝ)
    (f := fun Q : Space3 => inner ℝ q Q ^ n) (g := fun Q : Space3 => Real.exp (-(b * ‖Q‖ ^ 2))) (v := q)
    (by simp only [e1]
        refine ((integrable_pow_mul_exp hb q (n - 1)).const_mul (n * ‖q‖ ^ 2)).congr (ae_of_all _ fun Q => ?_)
        dsimp only; ring)
    (by simp only [e2]
        refine ((integrable_pow_mul_exp hb q (n + 1)).const_mul (-(2 * b))).congr (ae_of_all _ fun Q => ?_)
        dsimp only; ring)
    (integrable_pow_mul_exp hb q n) (fun Q _ => (d1 Q).differentiableAt) (fun Q _ => (d2 Q).differentiableAt)
  simp only [e1, e2] at key
  have a1 : ∫ Q : Space3, inner ℝ q Q ^ n * (-(2 * b) * (inner ℝ q Q * Real.exp (-(b * ‖Q‖ ^ 2)))) =
      -(2 * b) * ∫ Q : Space3, inner ℝ q Q ^ (n + 1) * Real.exp (-(b * ‖Q‖ ^ 2)) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun Q => by dsimp only; ring)
  have a2 : ∫ Q : Space3, n * inner ℝ q Q ^ (n - 1) * ‖q‖ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) =
      n * ‖q‖ ^ 2 * ∫ Q : Space3, inner ℝ q Q ^ (n - 1) * Real.exp (-(b * ‖Q‖ ^ 2)) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun Q => by dsimp only; ring)
  rw [a1, a2] at key
  linarith

/-- **The first four moments**, with the number `N` of all and the mean square `σ² = |q|²/2b`. -/
theorem gaussian_moments : ∃ N σ : ℝ, N = ∫ Q : Space3, Real.exp (-(b * ‖Q‖ ^ 2)) ∧ σ = ‖q‖ ^ 2 / (2 * b) ∧
    ∫ Q : Space3, inner ℝ q Q ^ 1 * Real.exp (-(b * ‖Q‖ ^ 2)) = 0 ∧
    ∫ Q : Space3, inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) = σ * N ∧
    ∫ Q : Space3, inner ℝ q Q ^ 3 * Real.exp (-(b * ‖Q‖ ^ 2)) = 0 ∧
    ∫ Q : Space3, inner ℝ q Q ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) = 3 * σ ^ 2 * N := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h1 := moment_step hb q 0
  have h2 := moment_step hb q 1
  have h3 := moment_step hb q 2
  have h4 := moment_step hb q 3
  norm_num at h1 h2 h3 h4
  have hb' := hb.ne'
  have m1 : ∫ Q : Space3, inner ℝ q Q * Real.exp (-(b * ‖Q‖ ^ 2)) = 0 := h1.resolve_left hb'
  rw [m1, mul_zero] at h3
  have m3 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  have m2 : ∫ Q : Space3, inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) =
      ‖q‖ ^ 2 / (2 * b) * ∫ Q : Space3, Real.exp (-(b * ‖Q‖ ^ 2)) := by
    field_simp; linarith
  rw [m2] at h4
  refine ⟨by simpa only [pow_one] using m1, m2, m3, ?_⟩
  field_simp at h4 ⊢
  linarith

/-- The moments about another centre. -/
lemma shifted_moments (h : ℝ) :
    ∫ Q : Space3, (inner ℝ q Q + h) ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) ≤
        (‖q‖ ^ 2 / (2 * b) + h ^ 2) * ∫ Q : Space3, Real.exp (-(b * ‖Q‖ ^ 2)) ∧
      ∫ Q : Space3, (inner ℝ q Q + h) ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) ≤
        3 * (‖q‖ ^ 2 / (2 * b) + h ^ 2) ^ 2 * ∫ Q : Space3, Real.exp (-(b * ‖Q‖ ^ 2)) := by
  obtain ⟨N, σ, hN, hσ, m1, m2, m3, m4⟩ := gaussian_moments hb q
  rw [← hN, ← hσ]
  have hN0 : 0 ≤ N := by rw [hN]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have i := integrable_pow_mul_exp hb q
  have i0 : Integrable fun Q : Space3 => Real.exp (-(b * ‖Q‖ ^ 2)) := by simpa using i 0
  constructor
  · have e : ∀ Q : Space3, (inner ℝ q Q + h) ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) = inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) +
        2 * h * (inner ℝ q Q ^ 1 * Real.exp (-(b * ‖Q‖ ^ 2))) + h ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) := fun Q => by ring
    have j1 : Integrable fun Q : Space3 => inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) +
        2 * h * (inner ℝ q Q ^ 1 * Real.exp (-(b * ‖Q‖ ^ 2))) := (i 2).add ((i 1).const_mul _)
    simp only [e]
    rw [integral_add j1 (i0.const_mul _), integral_add (i 2) ((i 1).const_mul _), integral_const_mul, integral_const_mul, m1, m2, ← hN]
    linarith
  · have e : ∀ Q : Space3, (inner ℝ q Q + h) ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) = inner ℝ q Q ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) +
        4 * h * (inner ℝ q Q ^ 3 * Real.exp (-(b * ‖Q‖ ^ 2))) + 6 * h ^ 2 * (inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2))) +
          4 * h ^ 3 * (inner ℝ q Q ^ 1 * Real.exp (-(b * ‖Q‖ ^ 2))) + h ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) := fun Q => by ring
    have j1 : Integrable fun Q : Space3 => inner ℝ q Q ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) +
        4 * h * (inner ℝ q Q ^ 3 * Real.exp (-(b * ‖Q‖ ^ 2))) := (i 4).add ((i 3).const_mul _)
    have j2 : Integrable fun Q : Space3 => inner ℝ q Q ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) +
        4 * h * (inner ℝ q Q ^ 3 * Real.exp (-(b * ‖Q‖ ^ 2))) + 6 * h ^ 2 * (inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2))) :=
      j1.add ((i 2).const_mul _)
    have j3 : Integrable fun Q : Space3 => inner ℝ q Q ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) +
        4 * h * (inner ℝ q Q ^ 3 * Real.exp (-(b * ‖Q‖ ^ 2))) + 6 * h ^ 2 * (inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2))) +
          4 * h ^ 3 * (inner ℝ q Q ^ 1 * Real.exp (-(b * ‖Q‖ ^ 2))) := j2.add ((i 1).const_mul _)
    simp only [e]
    rw [integral_add j3 (i0.const_mul _), integral_add j2 ((i 1).const_mul _), integral_add j1 ((i 2).const_mul _),
      integral_add (i 4) ((i 3).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, m1, m2,
      m3, m4, ← hN]
    have : 0 ≤ h ^ 4 * N := by positivity
    nlinarith

end Moments

/-! ## B. Two Gaussian atoms -/

section Pair

variable {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3)

/-- The spread of the total momentum, along any direction, of the pairs with the relative wave number `k`: the width
`1/(4a)` with `a = s₁²μ₁² + s₂²μ₂²`, and how far the centre moves with the direction of the relative momentum. -/
noncomputable def totalSpread (s₁ s₂ μ₁ μ₂ k : ℝ) : ℝ :=
  1 / (4 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2)) + 4 * k ^ 2 * (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) ^ 2

include h₁ h₂ hμ

lemma totalSpread_pos (k : ℝ) : 0 < totalSpread s₁ s₂ μ₁ μ₂ k := by
  have h0 := totalWidth_pos h₁ h₂ hμ
  unfold totalSpread; positivity

omit hμ in
lemma integrable_pow_mul_sq (q : Space3) (n : ℕ) : Integrable fun P : Space3 => inner ℝ q (P - (q₁ + q₂)) ^ n *
    Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2 := by
  have h := (integrable_pow_mul_exp (by positivity : 0 < 2 * (s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2))) q n).comp_sub_right (q₁ + q₂)
  refine h.congr (ae_of_all _ fun P => ?_)
  dsimp only
  rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

variable {k : ℝ} (hk : 0 < k) {n₀ : Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3))
include hk hq

/-- Two relative momenta in the directions `e`, `e'`. -/
lemma integral_moment_mul (q : Space3) (e e' : Direction) :
    ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ 2 * (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3))) ≤
        ‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k *
          ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3)) ∧
      ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ 4 * (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3))) ≤
        3 * (‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 *
          ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3)) := by
  have h0 := totalWidth_pos h₁ h₂ hμ
  obtain ⟨a, ha⟩ : ∃ a, a = s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2 := ⟨_, rfl⟩
  rw [← ha] at h0
  obtain ⟨D, hD⟩ : ∃ D, D = k • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D, D = k • (e' : Space3) - (μ₂ • q₁ - μ₁ • q₂) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ((s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) / (2 * a)) • (D + D') := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖D + D'‖ ^ 2 / 2 + (s₁ ^ 2 + s₂ ^ 2) * ‖D - D'‖ ^ 2 / 2)) := ⟨_, rfl⟩
  have eq : ∀ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3)) =
      Real.exp (-(2 * a * ‖P - ((q₁ + q₂) - v)‖ ^ 2)) * C := fun P => by
    rw [pairAmp, pairAmp, ← hD, ← hD', ← Real.exp_add, hC, ← Real.exp_add, ← neg_add, ← neg_add, pairExponent_add h₁ h₂ hμ, ← ha, ← hv]
    have h3 : P - (q₁ + q₂) + v = P - ((q₁ + q₂) - v) := by abel
    rw [h3]
  have sh : ∀ G : ℝ → ℝ, ∫ P, G (inner ℝ q (P - (q₁ + q₂))) * (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) *
      pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3))) =
        C * ∫ Q : Space3, G (inner ℝ q Q + -inner ℝ q v) * Real.exp (-(2 * a * ‖Q‖ ^ 2)) := fun G => by
    rw [← integral_const_mul, ← integral_sub_right_eq_self (fun Q : Space3 => C * (G (inner ℝ q Q + -inner ℝ q v) *
      Real.exp (-(2 * a * ‖Q‖ ^ 2)))) ((q₁ + q₂) - v)]
    refine integral_congr_ae (ae_of_all _ fun P => ?_)
    dsimp only
    have e3 : inner ℝ q (P - (q₁ + q₂ - v)) + -inner ℝ q v = inner ℝ q (P - (q₁ + q₂)) := by
      rw [show P - (q₁ + q₂ - v) = (P - (q₁ + q₂)) + v by abel, inner_add_right]; ring
    rw [eq, e3]; ring
  have hC0 : 0 ≤ C := by rw [hC]; exact (Real.exp_pos _).le
  -- the centre
  have nv : ‖v‖ ^ 2 ≤ 4 * k ^ 2 * (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) ^ 2 / a ^ 2 := by
    have n1 : ∀ m : Direction, ‖k • (m : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ≤ 2 * k := fun m => by
      rw [hq]; refine (norm_sub_le _ _).trans ?_
      rw [LongTail.norm_ray hk, LongTail.norm_ray hk]; linarith
    have n2 : ‖D + D'‖ ≤ 4 * k := by
      have := norm_add_le D D'
      have := hD ▸ n1 e; have := hD' ▸ n1 e'
      linarith
    have n3 := pow_le_pow_left₀ (norm_nonneg _) n2 2
    rw [hv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc _ ≤ ((s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) / (2 * a)) ^ 2 * (4 * k) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have nh : ‖q‖ ^ 2 / (2 * (2 * a)) + (-inner ℝ q v) ^ 2 ≤ ‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q v) 2
    rw [sq_abs, mul_pow] at h3
    have h4 := mul_le_mul_of_nonneg_left nv (sq_nonneg ‖q‖)
    rw [neg_sq, totalSpread, ← ha, mul_add]
    have h5 : ‖q‖ ^ 2 / (2 * (2 * a)) = ‖q‖ ^ 2 * (1 / (4 * a)) := by ring
    linarith
  obtain ⟨m2, m4⟩ := shifted_moments (by positivity : 0 < 2 * a) q (-inner ℝ q v)
  have hN0 : 0 ≤ ∫ Q : Space3, Real.exp (-(2 * a * ‖Q‖ ^ 2)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have e0 := sh fun _ => 1
  simp only [one_mul] at e0
  have hz : 0 ≤ ‖q‖ ^ 2 / (2 * (2 * a)) + (-inner ℝ q v) ^ 2 := by positivity
  constructor
  · rw [sh fun y => y ^ 2, e0]
    calc _ ≤ C * ((‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k) * ∫ Q : Space3, Real.exp (-(2 * a * ‖Q‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (m2.trans (mul_le_mul_of_nonneg_right nh hN0)) hC0
      _ = _ := by ring
  · rw [sh fun y => y ^ 4, e0]
    have h6 := pow_le_pow_left₀ hz nh 2
    calc _ ≤ C * (3 * (‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 * ∫ Q : Space3, Real.exp (-(2 * a * ‖Q‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (m4.trans (mul_le_mul_of_nonneg_right (by linarith) hN0)) hC0
      _ = _ := by ring

/-- **The beam's atoms in one direction.** -/
theorem integral_moment_beam (q : Space3) (n : Direction) :
    ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ 2 * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n : Space3)) ^ 2 ≤
        ‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k * ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n : Space3)) ^ 2 ∧
      ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ 4 * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n : Space3)) ^ 2 ≤
        3 * (‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 * ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n : Space3)) ^ 2 := by
  simpa only [← pow_two (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ _ _)] using integral_moment_mul h₁ h₂ hμ q₁ q₂ hk hq q n n

omit hk hq in
/-- A bound for every pair of directions is one for the scattered atoms, which come from all directions of the beam. -/
lemma integral_scattered_le {w : Space3 → ℝ} (cw : Continuous w) {X : ℝ}
    (iw : Integrable fun P => w P * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2)
    (h : ∀ e e' : Direction, ∫ P, w P * (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3))) ≤
      X * ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3))) :
    ∫ P, w P * (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 ≤
      X * ∫ P, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 := by
  have cu : Continuous fun y : Space3 × (Direction × Direction) => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ y.1 (k • (y.2.1 : Space3)) *
      pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ y.1 (k • (y.2.2 : Space3)) :=
    (continuous_pairAmp q₁ q₂ continuous_fst (by fun_prop)).mul (continuous_pairAmp q₁ q₂ continuous_fst (by fun_prop))
  have ab : ∀ P (e e' : Direction), 0 ≤ pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3)) ∧
      pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e' : Space3)) ≤
        Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2 := fun P e e' => by
    have p1 := (pairAmp_pos (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ P (k • (e : Space3))).le
    have p2 := (pairAmp_pos (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ P (k • (e' : Space3))).le
    refine ⟨mul_nonneg p1 p2, ?_⟩
    rw [pow_two]
    exact mul_le_mul (pairAmp_le h₁ h₂ hμ q₁ q₂ _ _) (pairAmp_le h₁ h₂ hμ q₁ q₂ _ _) p2 (Real.exp_pos _).le
  have key : ∀ {g : Space3 → ℝ}, Continuous g →
      Integrable (fun P => g P * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2) →
      Integrable (fun y : Direction × Direction => ∫ P, g P * (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (y.1 : Space3)) *
        pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (y.2 : Space3)))) (solidAngle.prod solidAngle) ∧
      ∫ P, g P * (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 =
        ∫ y : Direction × Direction, (∫ P, g P * (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (y.1 : Space3)) *
          pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (y.2 : Space3)))) ∂(solidAngle.prod solidAngle) := fun {g} cg ig => by
    have i4 : Integrable (Function.uncurry fun (P : Space3) (y : Direction × Direction) => g P *
        (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (y.1 : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (y.2 : Space3))))
        (volume.prod (solidAngle.prod solidAngle)) := by
      refine (ig.norm.comp_fst (solidAngle.prod solidAngle)).mono' ((cg.comp continuous_fst).mul cu).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      obtain ⟨a1, a2⟩ := ab y.1 y.2.1 y.2.2
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul (g y.1), Real.norm_of_nonneg a1, Real.norm_of_nonneg (sq_nonneg (Real.exp _))]
      exact mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
    refine ⟨i4.integral_prod_right, ?_⟩
    rw [← integral_integral_swap i4]
    refine integral_congr_ae (ae_of_all _ fun P => ?_)
    dsimp only
    rw [integral_const_mul, pow_two, ← integral_prod_mul]
  obtain ⟨i1, e1⟩ := key cw iw
  have i0 := integrable_pow_mul_sq h₁ h₂ q₁ q₂ 0 0
  simp only [pow_zero] at i0
  obtain ⟨i2, e2⟩ := key (g := fun _ => 1) continuous_const i0
  simp only [one_mul] at i2 e2
  rw [e1, e2, ← integral_const_mul]
  exact integral_mono i1 (i2.const_mul X) fun y => h y.1 y.2

/-- **The scattered atoms.** -/
theorem integral_moment_scattered (q : Space3) :
    ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ 2 * (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 ≤
        ‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k *
          ∫ P, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 ∧
      ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ 4 * (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 ≤
        3 * (‖q‖ ^ 2 * totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 *
          ∫ P, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 :=
  ⟨integral_scattered_le h₁ h₂ hμ q₁ q₂ (by fun_prop) (integrable_pow_mul_sq h₁ h₂ q₁ q₂ q 2)
      fun e e' => (integral_moment_mul h₁ h₂ hμ q₁ q₂ hk hq q e e').1,
    integral_scattered_le h₁ h₂ hμ q₁ q₂ (by fun_prop) (integrable_pow_mul_sq h₁ h₂ q₁ q₂ q 4)
      fun e e' => (integral_moment_mul h₁ h₂ hμ q₁ q₂ hk hq q e e').2⟩

end Pair

end PhyslibColdAtoms.Scattering
