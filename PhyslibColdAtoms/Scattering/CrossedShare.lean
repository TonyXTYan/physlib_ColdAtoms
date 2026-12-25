/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedCollision
import PhyslibColdAtoms.Scattering.TotalMoments

/-!
# How many crossed pairs two Gaussian atoms make

## Overview

The atoms of two Gaussian packets have a relative momentum close to the sphere `|K| = k`, and the collision keeps `|K|`. A crossed pair
lies inside this sphere, so its amplitude falls off like a Gaussian in the distance `k - |K|`. The scattered atoms with a total momentum in
a window around the mean are nearly all of them once the window is wide against the spread.

## Key results

* `integral_scattered_sphere_le` : the scattered atoms on any sphere, summed over the total momentum.
* `integral_out_le` : **the number of atoms at any relative momentum `K` after the collision**,
  `≤ N (e^{-σ²|K - kn₀|²} + A e^{-σ²(k - |K|)²}/(2σ²k))²` for `|f| ≤ A`.
* `integral_window_ge` : **the scattered atoms in the window** `|P - P₀| < w`.

## Hypotheses

Those of `TwoGaussians`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

section Share

variable {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3)

lemma continuous_sphereSum (r : ℝ) : Continuous fun P => ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (e : Space3)) ∂solidAngle := by
  have cu : Continuous (Function.uncurry fun (P : Space3) (e : Direction) => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (e : Space3))) :=
    continuous_pairAmp q₁ q₂ continuous_fst ((continuous_subtype_val.comp continuous_snd).const_smul r)
  simpa using continuous_parametric_integral_of_continuous (μ := solidAngle) cu (isCompact_univ (X := Direction))

include h₁ h₂ hμ

omit hμ in
lemma integrable_env : Integrable fun P : Space3 => Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2 := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_sq h₁ h₂ q₁ q₂ 0 0

lemma sphereSum_le (r : ℝ) (P : Space3) : ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (e : Space3)) ∂solidAngle ≤
    4 * Real.pi * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) := by
  have h3 := integral_mono (μ := solidAngle) (integrable_direction (continuous_pairAmp q₁ q₂ (s₁ := s₁) (s₂ := s₂)
    (μ₁ := μ₁) (μ₂ := μ₂) (f := fun _ => P) continuous_const (continuous_subtype_val.const_smul r))) (integrable_const _)
    (fun e => pairAmp_le h₁ h₂ hμ q₁ q₂ P (r • (e : Space3)))
  refine h3.trans (le_of_eq ?_)
  rw [integral_const, solidAngle_univ, smul_eq_mul]

lemma integrable_sphereSum_sq (r : ℝ) :
    Integrable fun P => (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (e : Space3)) ∂solidAngle) ^ 2 := by
  refine ((integrable_env h₁ h₂ q₁ q₂).const_mul ((4 * Real.pi) ^ 2)).mono' ((continuous_sphereSum q₁ q₂ r).pow 2).aestronglyMeasurable
    (ae_of_all _ fun P => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le) (sphereSum_le h₁ h₂ hμ q₁ q₂ r P) 2

lemma integrable_pairAmp_sq (K : Space3) : Integrable fun P => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ^ 2 := by
  refine (integrable_env h₁ h₂ q₁ q₂).mono' ((continuous_pairAmp q₁ q₂ continuous_id continuous_const).pow 2).aestronglyMeasurable
    (ae_of_all _ fun P => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (pairAmp_pos _ _ _ _).le (pairAmp_le h₁ h₂ hμ q₁ q₂ P K) 2

lemma integral_pairAmp_sq (K : Space3) : ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ^ 2 = pairNumber s₁ s₂ μ₁ μ₂ *
    Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖K - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ^ 2 := by
  simp only [pow_two (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ _ _)]
  rw [integral_pairAmp_mul h₁ h₂ hμ, sub_self, norm_zero, ← two_smul ℝ, norm_smul, mul_pow, ← Real.exp_nat_mul]
  congr 2
  rw [Real.norm_of_nonneg zero_le_two]
  push_cast; ring

/-- **The scattered atoms on a sphere of any radius `r`, summed over the total momentum**: at most those of a beam with the width `σ`. -/
theorem integral_scattered_sphere_le (r : ℝ) :
    ∫ P, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (e : Space3)) ∂solidAngle) ^ 2 ≤ pairNumber s₁ s₂ μ₁ μ₂ *
      (∫ e : Direction, Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖r • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂solidAngle) ^ 2 := by
  have hN := pairNumber_pos h₁ h₂ hμ
  have cu : Continuous fun y : Space3 × (Direction × Direction) => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ y.1 (r • (y.2.1 : Space3)) *
      pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ y.1 (r • (y.2.2 : Space3)) :=
    (continuous_pairAmp q₁ q₂ continuous_fst (by fun_prop)).mul (continuous_pairAmp q₁ q₂ continuous_fst (by fun_prop))
  have i4 : Integrable (Function.uncurry fun (P : Space3) (y : Direction × Direction) =>
      pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (y.1 : Space3)) * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (y.2 : Space3)))
      (volume.prod (solidAngle.prod solidAngle)) := by
    refine ((integrable_env h₁ h₂ q₁ q₂).comp_fst (solidAngle.prod solidAngle)).mono' cu.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have p1 := (pairAmp_pos (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ y.1 (r • (y.2.1 : Space3))).le
    have p2 := (pairAmp_pos (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ y.1 (r • (y.2.2 : Space3))).le
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg p1 p2), pow_two]
    exact mul_le_mul (pairAmp_le h₁ h₂ hμ q₁ q₂ _ _) (pairAmp_le h₁ h₂ hμ q₁ q₂ _ _) p2 (Real.exp_pos _).le
  have e1 : ∫ P, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (e : Space3)) ∂solidAngle) ^ 2 =
      ∫ y : Direction × Direction, (∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (y.1 : Space3)) *
        pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (r • (y.2 : Space3))) ∂(solidAngle.prod solidAngle) := by
    rw [← integral_integral_swap i4]
    refine integral_congr_ae (ae_of_all _ fun P => ?_)
    dsimp only
    rw [pow_two, ← integral_prod_mul]
  obtain ⟨g, hg⟩ : ∃ g : Direction → ℝ, g = fun e : Direction =>
    Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖r • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; fun_prop
  have e2 : (∫ e : Direction, Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖r • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂solidAngle) ^ 2 =
      ∫ y : Direction × Direction, g y.1 * g y.2 ∂(solidAngle.prod solidAngle) := by
    rw [integral_prod_mul, pow_two, hg]
  rw [e1, e2, ← integral_const_mul]
  refine integral_mono i4.integral_prod_right (((integrable_direction cg).mul_prod (integrable_direction cg)).const_mul _) fun y => ?_
  simp only [hg]
  rw [integral_pairAmp_mul h₁ h₂ hμ, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hN.le
  have h3 := relativeWidthSq_le h₁ h₂ hμ
  have h4 := parallelogram_law_with_norm ℝ (r • (y.1 : Space3) - (μ₂ • q₁ - μ₁ • q₂)) (r • (y.2 : Space3) - (μ₂ • q₁ - μ₁ • q₂))
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖(r • (y.1 : Space3) - (μ₂ • q₁ - μ₁ • q₂)) - (r • (y.2 : Space3) - (μ₂ • q₁ - μ₁ • q₂))‖)
  have h6 := congrArg (fun z => relativeWidthSq s₁ s₂ μ₁ μ₂ * z) h4
  linarith

variable {k : ℝ} (hk : 0 < k) {n₀ : Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3))
include hk hq

/-- The beam on a sphere of another radius: the distance of the two spheres costs a Gaussian factor. -/
lemma sphere_exp_eq {r : ℝ} (hr : 0 < r) :
    ∫ e : Direction, Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖r • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂solidAngle =
      Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - r) ^ 2)) * (Real.pi * (1 - Real.exp (-(4 * (relativeWidthSq s₁ s₂ μ₁ μ₂ * (k * r))))) /
        (relativeWidthSq s₁ s₂ μ₁ μ₂ * (k * r))) := by
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  obtain ⟨σ, hσ'⟩ : ∃ σ, σ = relativeWidthSq s₁ s₂ μ₁ μ₂ := ⟨_, rfl⟩
  rw [← hσ'] at hσ ⊢
  have hz : 0 < σ * (k * r) := by positivity
  have h := integral_exp_beam (Real.sqrt_pos.2 hz).ne' n₀
  rw [Real.sq_sqrt hz.le] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  have a1 : ‖(e : Space3)‖ = 1 := by simp
  have a2 : ‖(n₀ : Space3)‖ = 1 := by simp
  rw [hq, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, a1, a2,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hk.le]
  ring

lemma sphere_exp_le {r : ℝ} (hr : 0 < r) :
    r * ∫ e : Direction, Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖r • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂solidAngle ≤
      Real.pi / (relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - r) ^ 2)) := by
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  have hπ := Real.pi_pos
  rw [sphere_exp_eq h₁ h₂ hμ q₁ q₂ hk hq hr]
  generalize relativeWidthSq s₁ s₂ μ₁ μ₂ = σ at *
  have h1 : 1 - Real.exp (-(4 * (σ * (k * r)))) ≤ 1 := by linarith [Real.exp_pos (-(4 * (σ * (k * r))))]
  calc _ = Real.pi / (σ * k) * Real.exp (-(σ * (k - r) ^ 2)) * (1 - Real.exp (-(4 * (σ * (k * r))))) := by field_simp
    _ ≤ Real.pi / (σ * k) * Real.exp (-(σ * (k - r) ^ 2)) * 1 := by gcongr
    _ = _ := mul_one _

/-- **The number of atoms at any relative momentum `K` after the collision**, summed over the total momentum, where the scattering
amplitude is at most `A`. -/
theorem integral_out_le {L : LongTail} {K : Space3} {A : ℝ} (hA0 : 0 ≤ A) (hA : K ≠ 0 → ∀ e n : Direction, ‖L.fullAmplitude ‖K‖ e n‖ ≤ A)
    (co : Continuous fun P => L.outMomenta (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) K) :
    Integrable (fun P => ‖L.outMomenta (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) K‖ ^ 2) ∧
      ∫ P, ‖L.outMomenta (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) K‖ ^ 2 ≤ pairNumber s₁ s₂ μ₁ μ₂ *
        (Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖K - k • (n₀ : Space3)‖ ^ 2)) +
          A / (2 * relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖K‖) ^ 2))) ^ 2 := by
  have hπ := Real.pi_pos
  have hN := pairNumber_pos h₁ h₂ hμ
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  have e2 : ∀ P K, ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖ = pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K := fun P K => by
    rw [twoAtoms_eq hμ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
  obtain ⟨c, hc⟩ : ∃ c, c = ‖K‖ / (2 * Real.pi) * A := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨v, hv⟩ : ∃ v : Space3 → ℝ, v = fun P => c *
    ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (‖K‖ • (e : Space3)) ∂solidAngle := ⟨_, rfl⟩
  have v0 : ∀ P, 0 ≤ v P := fun P => by
    rw [hv]; exact mul_nonneg c0 (integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le)
  have cv : Continuous v := by rw [hv]; exact continuous_const.mul (continuous_sphereSum q₁ q₂ _)
  -- the scattered part
  have hs : ∀ P, ‖L.scatteredMomenta (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) K‖ ≤ v P := fun P => by
    rcases eq_or_ne K 0 with h0 | h0
    · rw [h0, LongTail.scatteredMomenta, norm_zero]; simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_mul, norm_zero]
      exact v0 P
    · have hK : 0 < ‖K‖ := norm_pos_iff.2 h0
      obtain ⟨n, hn⟩ : ∃ n : Direction, K = ‖K‖ • (n : Space3) :=
        ⟨⟨‖K‖⁻¹ • K, by simp [norm_smul, hK.ne']⟩, by simp [smul_smul, hK.ne']⟩
      have e := LongTail.scatteredMomenta_smul (L := L) (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) n hK
      rw [← hn] at e
      have e3 : ‖Complex.I * (‖K‖ : ℂ) / (2 * Real.pi)‖ = ‖K‖ / (2 * Real.pi) := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm]
        congr 1
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [e, norm_mul, e3, hv]
      dsimp only
      rw [hc, mul_assoc, ← integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine norm_integral_le_of_norm_le ((integrable_direction (continuous_pairAmp q₁ q₂ (f := fun _ => P) continuous_const
        (continuous_subtype_val.const_smul ‖K‖))).const_mul A) (ae_of_all _ fun e => ?_)
      rw [norm_mul, e2, mul_comm]
      exact mul_le_mul_of_nonneg_right (hA h0 e n) (pairAmp_pos _ _ _ _).le
  have hf : ∀ P, |‖L.outMomenta (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P) K‖| ≤ |pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K| + |v P| := fun P => by
    rw [abs_norm, abs_of_nonneg (pairAmp_pos _ _ _ _).le, abs_of_nonneg (v0 P), LongTail.outMomenta]
    refine (norm_add_le _ _).trans (add_le_add (e2 P K).le (hs P))
  have iv : Integrable fun P => v P ^ 2 := by
    rw [hv]; simp only [mul_pow c]
    exact (integrable_sphereSum_sq h₁ h₂ hμ q₁ q₂ _).const_mul _
  have iu := integrable_pairAmp_sq h₁ h₂ hμ q₁ q₂ K
  have cp : Continuous fun P => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K := continuous_pairAmp q₁ q₂ continuous_id continuous_const
  refine ⟨((iu.const_mul 2).add (iv.const_mul 2)).mono' (co.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun P => ?_), ?_⟩
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf P) 2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K| - |v P|), sq_abs (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K), sq_abs (v P)]
  · obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖K - k • (n₀ : Space3)‖ ^ 2)) := ⟨_, rfl⟩
    obtain ⟨E', hE'⟩ : ∃ E, E = A / (2 * relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖K‖) ^ 2)) := ⟨_, rfl⟩
    have E0 : 0 ≤ E := by rw [hE]; positivity
    have E0' : 0 ≤ E' := by rw [hE']; positivity
    have b1 : ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ^ 2 ≤ (Real.sqrt (pairNumber s₁ s₂ μ₁ μ₂) * E) ^ 2 := by
      rw [integral_pairAmp_sq h₁ h₂ hμ, hq, ← hE, mul_pow, Real.sq_sqrt hN.le]
    have b2 : ∫ P, v P ^ 2 ≤ (Real.sqrt (pairNumber s₁ s₂ μ₁ μ₂) * E') ^ 2 := by
      have h3 := integral_scattered_sphere_le h₁ h₂ hμ q₁ q₂ ‖K‖
      rw [hv]
      simp only [mul_pow c]
      rw [integral_const_mul, mul_pow, Real.sq_sqrt hN.le]
      refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ?_
      rw [mul_left_comm, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg c0 (integral_nonneg fun _ => (Real.exp_pos _).le)) ?_ 2) hN.le
      rw [hc]
      rcases (norm_nonneg K).eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_div, zero_mul]; exact E0'
      · have h4 := mul_le_mul_of_nonneg_left (sphere_exp_le h₁ h₂ hμ q₁ q₂ hk hq h0) (by positivity : 0 ≤ A / (2 * Real.pi))
        refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq ?_))
        rw [hE']; field_simp
    have h5 := integral_sq_le_of_le_add cp.aestronglyMeasurable cv.aestronglyMeasurable iu iv hf (by positivity) (by positivity) b1 b2
    refine h5.trans (le_of_eq ?_)
    rw [← mul_add, mul_pow, Real.sq_sqrt hN.le, hE, hE']

/-- **The scattered atoms with a total momentum in the window** `|P - P₀| < w`. All but a small part `θ` of their amplitude is there. -/
theorem integral_window_ge {w θ : ℝ} (hw : 0 ≤ w) (hθ1 : θ ≤ 1)
    (hθ : 2 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ μ₁ μ₂) * Real.exp (-((s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ) :
    pairNumber s₁ s₂ μ₁ μ₂ * ((1 - θ) * (Real.pi * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))) / ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))) ^ 2 ≤
      ∫ P in Metric.ball (q₁ + q₂) w, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 := by
  have hπ := Real.pi_pos
  have hN := pairNumber_pos h₁ h₂ hμ
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  have hσs := relativeWidthSq_le h₁ h₂ hμ
  have ha := totalWidth_pos h₁ h₂ hμ
  obtain ⟨N, hN'⟩ : ∃ N, N = pairNumber s₁ s₂ μ₁ μ₂ := ⟨_, rfl⟩
  obtain ⟨σ, hσ'⟩ : ∃ σ, σ = relativeWidthSq s₁ s₂ μ₁ μ₂ := ⟨_, rfl⟩
  obtain ⟨a, ha'⟩ : ∃ a, a = s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s₁ ^ 2 + s₂ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * Real.exp (-(a * w ^ 2 / 2)) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨I, hI⟩ : ∃ I : Space3 → ℝ, ∀ P, I P = ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Space3 → ℝ, ∀ P, h P = pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n₀ : Space3)) := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Real.pi * (1 - Real.exp (-(4 * (S * k ^ 2)))) / (S * k ^ 2) := ⟨_, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J, J = Real.pi * (1 - Real.exp (-(4 * (σ * k ^ 2)))) / (σ * k ^ 2) := ⟨_, rfl⟩
  have z : k • (n₀ : Space3) - (μ₂ • q₁ - μ₁ • q₂) = 0 := by rw [hq, sub_self]
  have hexp : ∀ x : ℝ, 0 < x → 0 < 1 - Real.exp (-(4 * x)) := fun x hx => by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hJ0 : 0 < J := by have := hexp (S * k ^ 2) (by positivity); rw [hJ]; positivity
  rw [← hσ'] at hσ hσs hθ
  rw [← ha'] at ha hθ
  rw [← hN'] at hN
  rw [← hS] at hσs hθ
  have hJ0' : 0 < J' := by have := hexp (σ * k ^ 2) (by positivity); rw [hJ']; positivity
  simp only [← hS, ← hJ, ← hN', ← hI]
  have cI : Continuous I := by rw [funext hI]; exact continuous_sphereSum q₁ q₂ k
  have ch : Continuous h := by rw [funext hh]; exact continuous_pairAmp q₁ q₂ continuous_id continuous_const
  have h0 : ∀ P, 0 ≤ h P := fun P => by rw [hh]; exact (pairAmp_pos _ _ _ _).le
  have I0 : ∀ P, 0 ≤ I P := fun P => by rw [hI]; exact integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le
  have i1 : Integrable fun P => I P ^ 2 := by simp only [hI]; exact integrable_sphereSum_sq h₁ h₂ hμ q₁ q₂ k
  have i2 : Integrable fun P => h P ^ 2 := by simp only [hh]; exact integrable_pairAmp_sq h₁ h₂ hμ q₁ q₂ _
  have i3 : Integrable fun P => I P * h P := (i1.add i2).mono' (cI.mul ch).aestronglyMeasurable (ae_of_all _ fun P => by
    rw [Real.norm_of_nonneg (mul_nonneg (I0 P) (h0 P))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (I P - h P), sq_nonneg (I P), sq_nonneg (h P)])
  -- the whole sums
  have f2 : ∫ P, h P ^ 2 = N := by
    simp only [hh]; rw [integral_pairAmp_sq h₁ h₂ hμ, z, hN']; simp
  have f1 : ∫ P, I P ^ 2 ≤ N * J' ^ 2 := by
    have h3 := integral_scattered_sphere_le h₁ h₂ hμ q₁ q₂ k
    rw [sphere_exp_eq h₁ h₂ hμ q₁ q₂ hk hq hk, sub_self, ← hσ', ← hN'] at h3
    simp only [hI]
    refine h3.trans (le_of_eq ?_)
    rw [hJ', ← pow_two k]; simp
  have f3 : N * J ≤ ∫ P, I P * h P := by
    have i4 : Integrable (Function.uncurry fun (P : Space3) (e : Direction) => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * h P)
        (volume.prod solidAngle) := by
      refine ((integrable_env h₁ h₂ q₁ q₂).comp_fst solidAngle).mono' ((continuous_pairAmp q₁ q₂ continuous_fst
        ((continuous_subtype_val.comp continuous_snd).const_smul k)).mul (ch.comp continuous_fst)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
      have p1 := (pairAmp_pos (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ y.1 (k • (y.2 : Space3))).le
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg p1 (h0 _)), pow_two]
      refine mul_le_mul (pairAmp_le h₁ h₂ hμ q₁ q₂ _ _) ?_ (h0 _) (Real.exp_pos _).le
      rw [hh]; exact pairAmp_le h₁ h₂ hμ q₁ q₂ _ _
    have e4 : ∫ P, I P * h P = ∫ e : Direction, (∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * h P) ∂solidAngle := by
      rw [← integral_integral_swap i4]
      refine integral_congr_ae (ae_of_all _ fun P => ?_)
      dsimp only
      rw [hI, integral_mul_const]
    have hJe : ∫ e : Direction, Real.exp (-(S * k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) ∂solidAngle = J := by
      have hy : 0 < S * k ^ 2 := by positivity
      have h3 := integral_exp_beam (Real.sqrt_pos.2 hy).ne' n₀
      rw [Real.sq_sqrt hy.le] at h3
      rw [h3, hJ]
    rw [e4, ← hJe, ← integral_const_mul]
    refine integral_mono (integrable_direction (by fun_prop)) i4.integral_prod_right fun e => ?_
    simp only [hh]
    rw [integral_pairAmp_mul h₁ h₂ hμ, ← hN', ← hσ', ← hS]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hN.le
    rw [z, add_zero, sub_zero, norm_ray_sub q₁ q₂ hk hq]
    have h5 := mul_le_mul_of_nonneg_right hσs (by positivity : 0 ≤ k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)
    linarith
  -- the tail of the window
  have eh : ∀ P, h P ^ 2 = Real.exp (-(2 * a * ‖P - (q₁ + q₂)‖ ^ 2)) := fun P => by
    rw [hh, pairAmp, z, pairExponent_eq, ← ha', ← Real.exp_nat_mul]
    congr 1; simp; ring
  have tail : ∫ P in (Metric.ball (q₁ + q₂) w)ᶜ, h P ^ 2 ≤ N * T ^ 2 := by
    have ie : Integrable fun P : Space3 => Real.exp (-(a * w ^ 2)) * Real.exp (-(a * ‖P - (q₁ + q₂)‖ ^ 2)) :=
      (integrable_exp_sq ha (q₁ + q₂)).const_mul _
    have g1 : ∫ P in (Metric.ball (q₁ + q₂) w)ᶜ, h P ^ 2 ≤
        ∫ P in (Metric.ball (q₁ + q₂) w)ᶜ, Real.exp (-(a * w ^ 2)) * Real.exp (-(a * ‖P - (q₁ + q₂)‖ ^ 2)) := by
      refine setIntegral_mono_on i2.integrableOn ie.integrableOn Metric.isOpen_ball.measurableSet.compl fun P hP => ?_
      have hP' : w ≤ ‖P - (q₁ + q₂)‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hP
      rw [eh, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hP' 2) ha.le
      linarith
    have g2 := setIntegral_le_integral (s := (Metric.ball (q₁ + q₂) w)ᶜ) ie (ae_of_all _ fun P => by positivity)
    have g3 : ∫ P : Space3, Real.exp (-(a * ‖P - (q₁ + q₂)‖ ^ 2)) ≤ 4 * N := by
      rw [integral_sub_right_eq_self (fun Q : Space3 => Real.exp (-(a * ‖Q‖ ^ 2))) (q₁ + q₂), hN', pairNumber, ← ha']
      have r1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space3) ha
      have r2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space3) (by positivity : 0 < 2 * a)
      simp only [neg_mul] at r1 r2
      rw [r1, r2]
      have r3 : Real.pi / a = 2 * (Real.pi / (2 * a)) := by field_simp
      rw [r3, Real.mul_rpow zero_le_two (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have r4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [r4]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      simp; norm_num
    have g4 := g1.trans g2
    rw [integral_const_mul] at g4
    refine g4.trans ?_
    have e5 : Real.exp (-(a * w ^ 2)) = Real.exp (-(a * w ^ 2 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have := mul_le_mul_of_nonneg_left g3 (Real.exp_pos (-(a * w ^ 2))).le
    refine this.trans (le_of_eq ?_)
    rw [hT, e5]; ring
  have out : ∫ P in (Metric.ball (q₁ + q₂) w)ᶜ, I P * h P ≤ N * (J' * T) := by
    have j1 : IntegrableOn (fun P => T / (2 * J') * I P ^ 2 + J' / (2 * T) * h P ^ 2) (Metric.ball (q₁ + q₂) w)ᶜ :=
      ((i1.const_mul _).add (i2.const_mul _)).integrableOn
    have g1 := setIntegral_mono i3.integrableOn j1 fun P => by
      have : 0 ≤ (T * I P - J' * h P) ^ 2 / (2 * (J' * T)) := by positivity
      have e : (T * I P - J' * h P) ^ 2 / (2 * (J' * T)) = T / (2 * J') * I P ^ 2 + J' / (2 * T) * h P ^ 2 - I P * h P := by field_simp; ring
      linarith
    rw [integral_add (i1.const_mul _).integrableOn (i2.const_mul _).integrableOn, integral_const_mul, integral_const_mul] at g1
    have g2 := (setIntegral_le_integral (s := (Metric.ball (q₁ + q₂) w)ᶜ) i1 (ae_of_all _ fun P => sq_nonneg _)).trans f1
    have g3 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ T / (2 * J'))
    have g4 := mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ J' / (2 * T))
    have e6 : T / (2 * J') * (N * J' ^ 2) + J' / (2 * T) * (N * T ^ 2) = N * (J' * T) := by field_simp; ring
    linarith
  -- `J' T ≤ θ J`
  have hJT : J' * T ≤ θ * J := by
    have g1 : J' ≤ S / σ * J := by
      have g2 : 1 - Real.exp (-(4 * (σ * k ^ 2))) ≤ 1 - Real.exp (-(4 * (S * k ^ 2))) := by
        refine sub_le_sub_left (Real.exp_le_exp.2 ?_) _
        have := mul_le_mul_of_nonneg_right hσs (sq_nonneg k)
        linarith
      rw [hJ, hJ']
      calc _ ≤ Real.pi * (1 - Real.exp (-(4 * (S * k ^ 2)))) / (σ * k ^ 2) := by gcongr
        _ = _ := by field_simp
    calc J' * T ≤ S / σ * J * T := by gcongr
      _ = 2 * (S / σ) * Real.exp (-(a * w ^ 2 / 2)) * J := by rw [hT]; ring
      _ ≤ θ * J := by gcongr
  have inn : N * ((1 - θ) * J) ≤ ∫ P in Metric.ball (q₁ + q₂) w, I P * h P := by
    have g1 := integral_add_compl (μ := volume) (Metric.isOpen_ball (x := q₁ + q₂) (ε := w)).measurableSet i3
    have := mul_le_mul_of_nonneg_left hJT hN.le
    linarith
  have ge0 : 0 ≤ ∫ P in Metric.ball (q₁ + q₂) w, (I P - (1 - θ) * J * h P) ^ 2 := integral_nonneg fun P => sq_nonneg _
  have e7 : ∫ P in Metric.ball (q₁ + q₂) w, (I P - (1 - θ) * J * h P) ^ 2 = (∫ P in Metric.ball (q₁ + q₂) w, I P ^ 2) -
      2 * ((1 - θ) * J) * (∫ P in Metric.ball (q₁ + q₂) w, I P * h P) + ((1 - θ) * J) ^ 2 * ∫ P in Metric.ball (q₁ + q₂) w, h P ^ 2 := by
    have j1 := (i3.const_mul (2 * ((1 - θ) * J))).integrableOn (s := Metric.ball (q₁ + q₂) w)
    have j2 := (i2.const_mul (((1 - θ) * J) ^ 2)).integrableOn (s := Metric.ball (q₁ + q₂) w)
    have i5 : IntegrableOn (fun P => I P ^ 2 - 2 * ((1 - θ) * J) * (I P * h P)) (Metric.ball (q₁ + q₂) w) := i1.integrableOn.sub j1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1.integrableOn j1, ← integral_add i5 j2]
    exact integral_congr_ae (ae_of_all _ fun P => by ring)
  have g5 := (setIntegral_le_integral (s := Metric.ball (q₁ + q₂) w) i2 (ae_of_all _ fun P => sq_nonneg _)).trans f2.le
  have hx : 0 ≤ (1 - θ) * J := mul_nonneg (by linarith) hJ0.le
  rw [e7] at ge0
  nlinarith [mul_le_mul_of_nonneg_left inn hx, mul_le_mul_of_nonneg_left g5 (sq_nonneg ((1 - θ) * J))]

end Share

end PhyslibColdAtoms.Scattering
