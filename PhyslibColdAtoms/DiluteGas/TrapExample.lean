/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.TrapLimit

/-!
# A trap for which the condensate is known

## Overview

`TrapLimit` assumes a positive solution `φ` of the Gross-Pitaevskii equation. Here is a trap where `φ` can be
written down, with the interaction on: `φ` is a Gaussian, and the trap is

  `V(x) = (ħ²/2m)(|x|² - 3) - g φ(x)²`,

a harmonic trap with a dip in the middle that makes up for the repulsion. So the assumptions of
`tendsto_trapGround` can be met for every coupling `g`, and for this trap nothing is assumed.

## Key results

* `gauss_gp` : the Gaussian solves the stationary Gross-Pitaevskii equation in this trap.
* `tendsto_trapGround_gauss` : **the limit of the energy of the gas in this trap**, with no assumption about `φ`.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter Constants
open ManyAtoms (Pos gradSq partialD gpEnergy)
open GrossPitaevskii (gpOperator FiniteEnergy)
open Scattering (ShortRange)
open scoped Topology

/-- `|x|²`. -/
noncomputable def sqDist (x : Pos 3) : ℝ := ∑ a, x a ^ 2

/-- The normalised Gaussian `π^{-3/4} e^{-|x|²/2}`. -/
noncomputable def gauss (x : Pos 3) : ℝ := √((√Real.pi ^ 3)⁻¹) * Real.exp (-(sqDist x / 2))

lemma sqDist_nonneg (x : Pos 3) : 0 ≤ sqDist x := sum_nonneg fun _ _ => sq_nonneg _

lemma contDiff_sqDist {n : WithTop ℕ∞} : ContDiff ℝ n sqDist :=
  ContDiff.sum fun a _ => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) a).pow 2

lemma contDiff_gauss {n : WithTop ℕ∞} : ContDiff ℝ n gauss :=
  contDiff_const.mul (contDiff_sqDist.div_const 2).neg.exp

lemma gauss_pos (x : Pos 3) : 0 < gauss x := by
  have := Real.pi_pos
  unfold gauss; positivity

lemma gauss_sq (x : Pos 3) : gauss x ^ 2 = (√Real.pi ^ 3)⁻¹ * Real.exp (-sqDist x) := by
  rw [gauss, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma exp_sqDist (b : ℝ) (x : Pos 3) : Real.exp (-(b * sqDist x)) = ∏ a, Real.exp (-b * x a ^ 2) := by
  rw [← Real.exp_sum, sqDist, ← mul_sum, neg_mul]

lemma integrable_exp_sqDist {b : ℝ} (hb : 0 < b) : Integrable fun x : Pos 3 => Real.exp (-(b * sqDist x)) := by
  simp only [exp_sqDist]
  exact Integrable.fintype_prod (f := fun _ : Fin 3 => fun t : ℝ => Real.exp (-b * t ^ 2))
    fun _ => integrable_exp_neg_mul_sq hb

lemma integral_gauss_sq : ∫ x, gauss x ^ 2 = 1 := by
  have h1 : ∀ x : Pos 3, gauss x ^ 2 = (√Real.pi ^ 3)⁻¹ * ∏ a, Real.exp (-1 * x a ^ 2) := fun x => by
    rw [gauss_sq, ← exp_sqDist, one_mul]
  simp only [h1]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-1 * t ^ 2)),
    integral_gaussian, div_one, Fintype.card_fin]
  exact inv_mul_cancel₀ (by have := Real.pi_pos; positivity)

lemma fderiv_sqDist (x : Pos 3) (a : Fin 3) : fderiv ℝ sqDist x (Pi.single a 1) = 2 * x a := by
  have h1 : HasFDerivAt sqDist ((2 : ℝ) • dotL x) x := by
    have h2 : ∀ a ∈ (univ : Finset (Fin 3)), HasFDerivAt (fun y : Pos 3 => y a ^ 2)
        ((2 * x a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) x := fun a _ => by
      have h3 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasFDerivAt (x := x)).pow 2
      simpa using h3
    refine (HasFDerivAt.fun_sum h2).congr_fderiv ?_
    rw [dotL, smul_sum]
    exact sum_congr rfl fun a _ => (smul_smul _ _ _).symm
  rw [h1.fderiv, _root_.smul_apply, dotL_single, smul_eq_mul]

lemma fderiv_gauss (x : Pos 3) (a : Fin 3) : fderiv ℝ gauss x (Pi.single a 1) = -(x a) * gauss x := by
  have h1 := ((contDiff_sqDist (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  have h2 := ((h1.mul_const (2⁻¹ : ℝ)).fun_neg.exp).const_mul √((√Real.pi ^ 3)⁻¹)
  have h3 : gauss = fun y => √((√Real.pi ^ 3)⁻¹) * Real.exp (-(sqDist y * 2⁻¹)) := by
    ext y; rw [gauss, div_eq_mul_inv]
  rw [h3, h2.fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, fderiv_sqDist, smul_eq_mul]
  ring

lemma lapR_gauss (x : Pos 3) : lapR gauss x = (sqDist x - 3) * gauss x := by
  have h1 : ∀ a, fderiv ℝ (fun y => fderiv ℝ gauss y (Pi.single a 1)) x (Pi.single a 1) =
      (x a ^ 2 - 1) * gauss x := fun a => by
    simp only [fderiv_gauss]
    have h2 : HasFDerivAt (fun y : Pos 3 => -(y a))
        (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasFDerivAt.fun_neg
    have h3 := h2.fun_mul ((contDiff_gauss (n := 1)).differentiable one_ne_zero x).hasFDerivAt
    rw [h3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, fderiv_gauss, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    ring
  rw [lapR, sum_congr rfl fun a _ => h1 a, ← sum_mul, sum_sub_distrib, sqDist]
  simp

lemma gradSq_gauss (x : Pos 3) : gradSq (fun y => (gauss y : ℂ)) x = sqDist x * gauss x ^ 2 := by
  rw [gradSq, sqDist, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [partialD_ofReal ((contDiff_gauss (n := 1)).differentiable one_ne_zero x), fderiv_gauss, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

lemma tendsto_gauss : Tendsto gauss (cocompact (Pos 3)) (𝓝 0) := by
  have h1 : Tendsto (fun x : Pos 3 => ‖x‖) (cocompact (Pos 3)) atTop := tendsto_norm_cocompact_atTop
  have h2 : Tendsto sqDist (cocompact (Pos 3)) atTop := by
    refine tendsto_atTop_mono (fun x => ?_) ((tendsto_pow_atTop two_ne_zero).comp h1)
    simp only [Function.comp_apply]
    rw [sqDist, ← eucl_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_eucl x) 2
  have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h2.atTop_div_const two_pos)).const_mul
    √((√Real.pi ^ 3)⁻¹)
  rw [mul_zero] at h3
  exact h3

/-- A harmonic trap with a dip that makes up for the repulsion of the atoms. -/
noncomputable def dipTrap (m g : ℝ) (x : Pos 3) : ℝ := ℏ ^ 2 / (2 * m) * (sqDist x - 3) - g * gauss x ^ 2

lemma continuous_dipTrap (m g : ℝ) : Continuous (dipTrap m g) := by
  have h1 := (contDiff_sqDist (n := 1)).continuous
  have h2 := (contDiff_gauss (n := 1)).continuous
  unfold dipTrap
  fun_prop

/-- **The Gaussian solves the stationary Gross-Pitaevskii equation** in this trap. -/
theorem gauss_gp (m g : ℝ) (x : Pos 3) :
    gpOperator m g (dipTrap m g) (fun x => (gauss x : ℂ)) x = (0 : ℝ) • (gauss x : ℂ) := by
  rw [gpOperator, lap_ofReal contDiff_gauss, lapR_gauss]
  simp only [Complex.real_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h : -(ℏ ^ 2 / (2 * m) * ((sqDist x - 3) * gauss x)) + dipTrap m g x * gauss x +
      g * gauss x ^ 2 * gauss x = 0 * gauss x := by rw [dipTrap]; ring
  exact_mod_cast h

lemma finiteEnergy_gauss (m g : ℝ) : FiniteEnergy (dipTrap m g) fun x => (gauss x : ℂ) := by
  have e2 : ∀ x, ‖(gauss x : ℂ)‖ ^ 2 = gauss x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e4 : ∀ x, ‖(gauss x : ℂ)‖ ^ 4 = gauss x ^ 2 * gauss x ^ 2 := fun x => by
    rw [show 4 = 2 + 2 from rfl, pow_add, e2]
  have c1 := (contDiff_sqDist (n := 1)).continuous
  have c2 := (contDiff_gauss (n := 1)).continuous
  set C := (√Real.pi ^ 3)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  have hle : ∀ x, gauss x ^ 2 ≤ C := fun x => by
    rw [gauss_sq]
    exact mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (neg_nonpos.2 (sqDist_nonneg x)))
  have i1 : Integrable fun x => gauss x ^ 2 := by
    simp only [gauss_sq]
    simpa using (integrable_exp_sqDist one_pos).const_mul C
  have i2 : Integrable fun x => sqDist x * gauss x ^ 2 := by
    refine ((integrable_exp_sqDist (b := 1 / 2) (by norm_num)).const_mul (2 * C)).mono'
      (c1.mul (c2.pow 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sqDist_nonneg x) (sq_nonneg _)), gauss_sq]
    have h1 := Real.add_one_le_exp (1 / 2 * sqDist x)
    have h2 : Real.exp (-sqDist x) = Real.exp (-(1 / 2 * sqDist x)) * Real.exp (-(1 / 2 * sqDist x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (1 / 2 * sqDist x) * Real.exp (-(1 / 2 * sqDist x)) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-(1 / 2 * sqDist x))
    have h5 : sqDist x * Real.exp (-(1 / 2 * sqDist x)) ≤ 2 := by nlinarith
    calc sqDist x * (C * Real.exp (-sqDist x))
        = C * Real.exp (-(1 / 2 * sqDist x)) * (sqDist x * Real.exp (-(1 / 2 * sqDist x))) := by rw [h2]; ring
      _ ≤ C * Real.exp (-(1 / 2 * sqDist x)) * 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have i3 : Integrable fun x => gauss x ^ 2 * gauss x ^ 2 := by
    refine (i1.const_mul C).mono' ((c2.pow 2).mul (c2.pow 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [e2] using i1
  · exact i2.congr (ae_of_all _ fun x => (gradSq_gauss x).symm)
  · simp only [e2]
    refine (((i2.const_mul (ℏ ^ 2 / (2 * m))).sub (i1.const_mul (3 * (ℏ ^ 2 / (2 * m))))).sub
      (i3.const_mul g)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, dipTrap]
    ring
  · simpa only [e4] using i3

/-- **The energy of the gas in a trap for which nothing is assumed about the condensate.** -/
theorem tendsto_trapGround_gauss {S : ShortRange} {m : ℝ} (hm : 0 < m) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => (lam * N) ^ 2 *
        trapGround m S (stretch (dipTrap m (pairCoupling m S / lam)) (lam * N)) N / N) atTop
      (𝓝 (gpEnergy m (pairCoupling m S / lam) (dipTrap m (pairCoupling m S / lam)) fun x => (gauss x : ℂ))) :=
  tendsto_trapGround hm hU hlam (continuous_dipTrap _ _) contDiff_gauss gauss_pos (gauss_gp m _) integral_gauss_sq
    tendsto_gauss (finiteEnergy_gauss m _)

end PhyslibColdAtoms.DiluteGas
