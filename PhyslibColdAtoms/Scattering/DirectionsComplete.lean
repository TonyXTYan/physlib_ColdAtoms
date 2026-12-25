/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import PhyslibColdAtoms.Scattering.Directions
import PhyslibColdAtoms.Scattering.PlaneWave

/-!
# The partial waves of all axes leave nothing out

## Overview

A square-integrable function of the direction whose integrals with `P_l(n·m)` vanish for every angular
momentum `l` and every axis `m` is zero. By Rayleigh's expansion its integrals with the plane waves
`e^{in·v}` vanish too, and by the Stone-Weierstrass theorem these are enough to approximate any
continuous function on the sphere.

## Key results

* `integral_planeWave_eq_zero` : from the Legendre polynomials to the plane waves.
* `ae_eq_zero_of_integral_legendre` : a square-integrable function is zero, up to a set of measure zero.
* `eq_zero_of_integral_legendre` : a continuous function is zero.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

lemma norm_direction (n : Direction) : ‖(n : Space3)‖ = 1 := by simp

lemma abs_inner_directions_le (n m : Direction) : |inner ℝ (n : Space3) (m : Space3)| ≤ 1 := by
  simpa using abs_real_inner_le_norm (n : Space3) (m : Space3)

variable {F : Direction → ℂ} (hF : Integrable F solidAngle)
  (h : ∀ (l : ℕ) (m : Direction),
    ∫ n, F n * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle = 0)
include hF h

/-- If all Legendre integrals vanish, so do the integrals with plane waves. -/
theorem integral_planeWave_eq_zero (v : Space3) :
    ∫ n, F n * Complex.exp (Complex.I * (inner ℝ (n : Space3) v : ℝ)) ∂solidAngle = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · by_cases hD : Nonempty Direction
    · simpa using h 0 hD.some
    · have := not_nonempty_iff.1 hD
      exact integral_of_isEmpty
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  let m : Direction := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0.ne']⟩
  have hin : ∀ n : Direction, inner ℝ (n : Space3) v = ‖v‖ * inner ℝ (n : Space3) (m : Space3) := fun n => by
    simp only [m, inner_smul_right]
    field_simp
  set b : ℕ → ℝ := fun l => 2 * (((l : ℝ) + 1) ^ 1 * (‖v‖ ^ l / ((2 * l + 1).doubleFactorial : ℕ)))
  have hb : Summable b := (summable_pow_div_doubleFactorial 1 ‖v‖).mul_left 2
  have hsum := hasSum_integral_of_dominated_convergence (μ := solidAngle)
    (F := fun l (n : Direction) => F n * planeTerm (inner ℝ (n : Space3) (m : Space3)) l ‖v‖)
    (f := fun n => F n * Complex.exp (Complex.I * (inner ℝ (n : Space3) v : ℝ)))
    (fun l n => ‖F n‖ * b l) (fun l => ?_) (fun l => ae_of_all _ fun n => ?_)
    (ae_of_all _ fun n => hb.mul_left ‖F n‖) (by simp only [tsum_mul_left]; exact hF.norm.mul_const _) (ae_of_all _ fun n => ?_)
  · refine hsum.unique ?_
    have h0 : ∀ l, ∫ n, F n * planeTerm (inner ℝ (n : Space3) (m : Space3)) l ‖v‖ ∂solidAngle = 0 := by
      intro l
      have e : ∀ n : Direction, F n * planeTerm (inner ℝ (n : Space3) (m : Space3)) l ‖v‖ =
          (2 * l + 1) * Complex.I ^ l * (sphBessel l ‖v‖ : ℝ) *
            (F n * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ)) := fun n => by
        rw [planeTerm]; push_cast; ring
      simp only [e, integral_const_mul, h l m, mul_zero]
    simp only [h0]
    exact hasSum_zero
  · exact hF.aestronglyMeasurable.mul (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_legendre l).comp (continuous_inner_direction _))))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_planeTerm_le (abs_inner_directions_le n m) l hv0) (norm_nonneg _)
  · rw [hin]
    exact (hasSum_planeWave (abs_inner_directions_le n m) hv0).mul_left (F n)

omit hF h in
/-- The plane wave `e^{in·v}` as a function of the direction. -/
private noncomputable def dirWave (v : Space3) : C(Direction, ℂ) :=
  ⟨fun n => Complex.exp (Complex.I * (inner ℝ (n : Space3) v : ℝ)),
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_inner_direction v)))⟩

omit hF h in
private lemma dirWave_mul (v w : Space3) : dirWave v * dirWave w = dirWave (v + w) := by
  ext n
  simp only [dirWave, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  rw [← Complex.exp_add, inner_add_right]
  push_cast
  ring_nf

omit hF h in
private lemma star_dirWave (v : Space3) : star (dirWave v) = dirWave (-v) := by
  ext n
  simp only [dirWave, ContinuousMap.star_apply, ContinuousMap.coe_mk]
  rw [Complex.star_def, ← Complex.exp_conj, inner_neg_right]
  simp

omit hF h in
/-- The sums of plane waves. -/
private noncomputable def dirWaves : StarSubalgebra ℂ C(Direction, ℂ) where
  toSubalgebra := (Submodule.span ℂ (range dirWave)).toSubalgebra
    (Submodule.subset_span ⟨0, by ext n; simp [dirWave]⟩) (fun x y hx hy => by
      have h1 := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      exact ⟨v + w, (dirWave_mul v w).symm⟩)
  star_mem' := by
    intro a ha
    change a ∈ Submodule.span ℂ (range dirWave) at ha
    change star a ∈ Submodule.span ℂ (range dirWave)
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact Submodule.subset_span ⟨-v, (star_dirWave v).symm⟩
    | zero => rw [star_zero]; exact zero_mem _
    | add x y _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
    | smul c x _ h1 => rw [star_smul]; exact Submodule.smul_mem _ _ h1

omit hF h in
private lemma exp_I_ne_one : Complex.exp Complex.I ≠ 1 := fun h1 => by
  have h2 := congrArg Complex.re h1
  rw [← one_mul Complex.I, ← Complex.ofReal_one, Complex.exp_ofReal_mul_I_re, Complex.ofReal_one,
    Complex.one_re] at h2
  have h3 := Real.cos_lt_one_div_sqrt_sq_add_one (x := 1) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three]) one_ne_zero
  have h4 : 1 / √((1 : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 (by norm_num)
  linarith

omit hF h in
private lemma exists_dirWave_ne {n m : Direction} (hnm : n ≠ m) : ∃ v, dirWave v n ≠ dirWave v m := by
  -- a wave along `n - m`, short enough
  obtain ⟨w, hw⟩ : ∃ w, w = (n : Space3) - m := ⟨_, rfl⟩
  have hne : w ≠ 0 := by rw [hw]; exact sub_ne_zero.2 fun h => hnm (Subtype.ext h)
  have hw0 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
  refine ⟨(‖w‖ ^ 2)⁻¹ • w, fun h => ?_⟩
  simp only [dirWave, ContinuousMap.coe_mk, inner_smul_right] at h
  obtain ⟨x, hx⟩ : ∃ x, x = (‖w‖ ^ 2)⁻¹ * inner ℝ (n : Space3) w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (‖w‖ ^ 2)⁻¹ * inner ℝ (m : Space3) w := ⟨_, rfl⟩
  have hxy : x - y = 1 := by
    rw [hx, hy, ← mul_sub, ← inner_sub_left, ← hw, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hw0.ne']
  rw [← hx, ← hy] at h
  refine exp_I_ne_one ?_
  have h1 : Complex.exp (Complex.I * x - Complex.I * y) = 1 := by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  rwa [← mul_sub, ← Complex.ofReal_sub, hxy, Complex.ofReal_one, mul_one] at h1

omit hF h in
private lemma dirWaves_separates : dirWaves.SeparatesPoints := by
  intro n m hnm
  obtain ⟨v, hv⟩ := exists_dirWave_ne hnm
  exact ⟨dirWave v, ⟨dirWave v, Submodule.subset_span ⟨v, rfl⟩, rfl⟩, hv⟩

/-- The integral with any continuous function vanishes. -/
theorem integral_mul_continuous_eq_zero (g : C(Direction, ℂ)) : ∫ n, F n * g n ∂solidAngle = 0 := by
  have hint : ∀ g : C(Direction, ℂ), Integrable (fun n => F n * g n) solidAngle := fun g =>
    hF.mul_bdd (c := ‖g‖) g.continuous.aestronglyMeasurable (ae_of_all _ fun n => g.norm_coe_le_norm n)
  have hcont : Continuous fun g : C(Direction, ℂ) => ∫ n, F n * g n ∂solidAngle := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (∫ n, ‖F n‖ ∂solidAngle)) fun g g' => ?_).continuous
    rw [dist_eq_norm, ← integral_sub (hint g) (hint g')]
    have h1 : ‖∫ n, (F n * g n - F n * g' n) ∂solidAngle‖ ≤ ∫ n, ‖F n‖ * dist g g' ∂solidAngle := by
      refine norm_integral_le_of_norm_le (hF.norm.mul_const _) (ae_of_all _ fun n => ?_)
      rw [← mul_sub, norm_mul, ← dist_eq_norm (g n)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist n) (norm_nonneg _)
    rw [integral_mul_const] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hcl : IsClosed {g : C(Direction, ℂ) | ∫ n, F n * g n ∂solidAngle = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : (dirWaves : Set C(Direction, ℂ)) ⊆ {g | ∫ n, F n * g n ∂solidAngle = 0} := by
    intro a ha
    change a ∈ Submodule.span ℂ (range dirWave) at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact integral_planeWave_eq_zero hF h v
    | zero => simp
    | add x y _ _ h1 h2 =>
      simp only [mem_ofPred_eq, ContinuousMap.add_apply, mul_add] at h1 h2 ⊢
      rw [integral_add (hint x) (hint y), h1, h2, add_zero]
    | smul c x _ h1 =>
      simp only [mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [mul_left_comm _ c, integral_const_mul, h1, mul_zero]
  have hg : g ∈ closure (dirWaves : Set C(Direction, ℂ)) := by
    have h1 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      dirWaves dirWaves_separates
    have h2 : g ∈ (dirWaves.topologicalClosure : StarSubalgebra ℂ C(Direction, ℂ)) := by
      rw [h1]; trivial
    exact h2
  exact hcl.closure_subset_iff.2 hsub hg

omit hF in
/-- **The partial waves of all axes leave nothing out**, for a square-integrable function of the direction. -/
theorem ae_eq_zero_of_integral_legendre (hF : MemLp F 2 solidAngle) : F =ᵐ[solidAngle] 0 := by
  have hz : hF.toLp F = 0 := by
    refine (ContinuousMap.toLp_denseRange ℂ solidAngle ℂ (p := 2) (by norm_num)).eq_zero_of_inner_right ℂ fun g => ?_
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_mul_continuous_eq_zero (hF.integrable (by norm_num)) h (star g))
    filter_upwards [hF.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) solidAngle g] with n h1 h2
    rw [h1, h2, RCLike.inner_apply]; rfl
  exact hF.coeFn_toLp.symm.trans (by rw [hz]; exact Lp.coeFn_zero _ _ _)

omit hF h in
/-- **The partial waves of all axes leave nothing out**, for a continuous function of the direction. -/
theorem eq_zero_of_integral_legendre (hF : Continuous F) (h : ∀ (l : ℕ) (m : Direction),
    ∫ n, F n * (legendre l (inner ℝ (n : Space3) (m : Space3)) : ℝ) ∂solidAngle = 0) : F = 0 := by
  have : solidAngle.IsOpenPosMeasure :=
    inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure Space3).toSphere)
  exact (hF.ae_eq_iff_eq solidAngle continuous_zero).1
    (ae_eq_zero_of_integral_legendre h (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)))

end PhyslibColdAtoms.Scattering
