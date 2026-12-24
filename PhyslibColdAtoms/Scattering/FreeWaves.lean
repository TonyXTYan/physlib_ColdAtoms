/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The free waves of every angular momentum

## Overview

A free particle with angular momentum `l` has the radial equation `f'' = (l(l+1)/x² - 1) f`, with
`x = kr`. Its two solutions are written here as `ŝ_l = x^{-l} S_l` and `ĉ_l = x^{-l} C_l`, where

`S_0 = sin`, `C_0 = cos`, `S_l(x) = ∫₀ˣ t S_{l-1}(t) dt`, `C_l(x) = (2l-1)!! + ∫₀ˣ t C_{l-1}(t) dt`.

In the usual notation `ŝ_l = x j_l(x)` and `ĉ_l = -x y_l(x)`, the spherical Bessel functions.

## Key results

* `hasDerivAt_freeS`, `hasDerivAt_freeS'` : they solve the equation, and so does every combination;
  `freeS_mul_freeC'_sub` : `ŝ ĉ' - ŝ' ĉ = -1`.
* `tendsto_freeS`, `tendsto_freeC` : far away they are `sin(x - lπ/2)` and `cos(x - lπ/2)`.
* `freeS_le`, `freeS_nonneg`, `freeS'_nonneg` : `0 ≤ ŝ_l ≤ x^{l+1}/(2l+1)!!`, growing, for
  `0 < x ≤ 1`.
* `free_match_le` : a wave with `x u' ≥ u > 0` at some `x ≤ 1`, or `u = 0` there, is nearly all `ŝ_l`:
  its part `ĉ_l` is smaller by the factor `x^{2l+1}/((2l+1)!!(2l-1)!!)`, for `l ≥ 1`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

/-! ## A. The waves times `x^l` -/

/-- `x^l ŝ_l(x)`. -/
noncomputable def besS : ℕ → ℝ → ℝ
  | 0 => Real.sin
  | l + 1 => fun x => ∫ t in (0 : ℝ)..x, t * besS l t

/-- `x^l ĉ_l(x)`. -/
noncomputable def besC : ℕ → ℝ → ℝ
  | 0 => Real.cos
  | l + 1 => fun x => ((2 * l + 1)‼ : ℕ) + ∫ t in (0 : ℝ)..x, t * besC l t

lemma continuous_besS (l : ℕ) : Continuous (besS l) := by
  induction l with
  | zero => exact Real.continuous_sin
  | succ l ih =>
    exact intervalIntegral.continuous_primitive
      (fun a b => (continuous_id.mul ih).intervalIntegrable a b) 0

lemma continuous_besC (l : ℕ) : Continuous (besC l) := by
  induction l with
  | zero => exact Real.continuous_cos
  | succ l ih => exact continuous_const.add (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => (continuous_id.mul ih).intervalIntegrable a b) 0)

lemma hasDerivAt_besS_succ (l : ℕ) (x : ℝ) : HasDerivAt (besS (l + 1)) (x * besS l x) x :=
  ((continuous_id.mul (continuous_besS l)).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma hasDerivAt_besC_succ (l : ℕ) (x : ℝ) : HasDerivAt (besC (l + 1)) (x * besC l x) x :=
  ((continuous_id.mul (continuous_besC l)).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- A function that has zero slope is constant. -/
private lemma eq_of_slope {f g f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (f' x) x) (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have h := is_const_of_deriv_eq_zero (f := fun x => f x - g x)
    (fun x => ((hf x).sub (hg x)).differentiableAt)
    (fun x => ((hf x).sub (hg x)).deriv.trans (sub_self _)) x 0
  simp only [h0, sub_self] at h
  linarith

/-- `S_{l+2} = (2l+3) S_{l+1} - x² S_l`, and `S_1 = sin x - x cos x`. -/
lemma besS_one (x : ℝ) : besS 1 x = Real.sin x - x * Real.cos x := by
  refine eq_of_slope (g := fun x => Real.sin x - x * Real.cos x) (hasDerivAt_besS_succ 0)
    (fun x => ?_) (by simp [besS]) x
  refine ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).congr_deriv ?_
  simp [besS]

lemma besC_one (x : ℝ) : besC 1 x = Real.cos x + x * Real.sin x := by
  refine eq_of_slope (g := fun x => Real.cos x + x * Real.sin x) (hasDerivAt_besC_succ 0)
    (fun x => ?_) (by simp [besC]) x
  refine ((Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))).congr_deriv ?_
  simp [besC]

lemma besS_add_two (l : ℕ) (x : ℝ) :
    besS (l + 2) x = (2 * l + 3) * besS (l + 1) x - x ^ 2 * besS l x := by
  induction l generalizing x with
  | zero =>
    refine eq_of_slope
      (g := fun x => (2 * ((0 : ℕ) : ℝ) + 3) * besS (0 + 1) x - x ^ 2 * besS (0) x)
      (hasDerivAt_besS_succ 1) (fun x => ?_) (by simp [besS]) x
    refine (((hasDerivAt_besS_succ 0 x).const_mul _).sub
      ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sin x))).congr_deriv ?_
    rw [besS_one]
    simp only [besS]
    push_cast
    ring
  | succ l ih =>
    refine eq_of_slope
      (g := fun x => (2 * ((l + 1 : ℕ) : ℝ) + 3) * besS (l + 1 + 1) x - x ^ 2 * besS (l + 1) x)
      (hasDerivAt_besS_succ (l + 2)) (fun x => ?_) (by simp [besS]) x
    refine (((hasDerivAt_besS_succ (l + 1) x).const_mul _).sub
      ((hasDerivAt_pow 2 x).mul (hasDerivAt_besS_succ l x))).congr_deriv ?_
    rw [ih]
    push_cast
    ring

lemma besC_zero (l : ℕ) : besC (l + 1) 0 = ((2 * l + 1)‼ : ℕ) := by simp [besC]

lemma besC_add_two (l : ℕ) (x : ℝ) :
    besC (l + 2) x = (2 * l + 3) * besC (l + 1) x - x ^ 2 * besC l x := by
  have h0 : ∀ l : ℕ, besC (l + 2) 0 = (2 * l + 3) * besC (l + 1) 0 - 0 ^ 2 * besC l 0 := fun l => by
    rw [besC_zero, besC_zero, show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, Nat.doubleFactorial]
    push_cast
    ring
  induction l generalizing x with
  | zero =>
    refine eq_of_slope
      (g := fun x => (2 * ((0 : ℕ) : ℝ) + 3) * besC (0 + 1) x - x ^ 2 * besC (0) x)
      (hasDerivAt_besC_succ 1) (fun x => ?_) (h0 0) x
    refine (((hasDerivAt_besC_succ 0 x).const_mul _).sub
      ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_cos x))).congr_deriv ?_
    rw [besC_one]
    simp only [besC]
    push_cast
    ring
  | succ l ih =>
    refine eq_of_slope
      (g := fun x => (2 * ((l + 1 : ℕ) : ℝ) + 3) * besC (l + 1 + 1) x - x ^ 2 * besC (l + 1) x)
      (hasDerivAt_besC_succ (l + 2)) (fun x => ?_) (h0 (l + 1)) x
    refine (((hasDerivAt_besC_succ (l + 1) x).const_mul _).sub
      ((hasDerivAt_pow 2 x).mul (hasDerivAt_besC_succ l x))).congr_deriv ?_
    rw [ih]
    push_cast
    ring

/-! ## B. The free waves -/

/-- **The free wave `ŝ_l = x j_l(x)`**, regular at the origin. -/
noncomputable def freeS (l : ℕ) (x : ℝ) : ℝ := besS l x / x ^ l

/-- **The free wave `ĉ_l = -x y_l(x)`**, singular at the origin for `l ≥ 1`. -/
noncomputable def freeC (l : ℕ) (x : ℝ) : ℝ := besC l x / x ^ l

/-- Slope of `freeS`. -/
noncomputable def freeS' : ℕ → ℝ → ℝ
  | 0 => Real.cos
  | l + 1 => fun x => freeS l x - (l + 1) / x * freeS (l + 1) x

/-- Slope of `freeC`. -/
noncomputable def freeC' : ℕ → ℝ → ℝ
  | 0 => fun x => -Real.sin x
  | l + 1 => fun x => freeC l x - (l + 1) / x * freeC (l + 1) x

lemma freeS_zero : freeS 0 = Real.sin := by funext x; simp [freeS, besS]

lemma freeC_zero : freeC 0 = Real.cos := by funext x; simp [freeC, besC]

lemma hasDerivAt_freeS (l : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (freeS l) (freeS' l x) x := by
  cases l with
  | zero => rw [freeS_zero]; exact Real.hasDerivAt_sin x
  | succ l =>
    refine ((hasDerivAt_besS_succ l x).div (hasDerivAt_pow (l + 1) x)
      (pow_ne_zero _ hx)).congr_deriv ?_
    simp only [freeS', freeS, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

lemma hasDerivAt_freeC (l : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (freeC l) (freeC' l x) x := by
  cases l with
  | zero => rw [freeC_zero]; exact Real.hasDerivAt_cos x
  | succ l =>
    refine ((hasDerivAt_besC_succ l x).div (hasDerivAt_pow (l + 1) x)
      (pow_ne_zero _ hx)).congr_deriv ?_
    simp only [freeC', freeC, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-- `x ŝ_{l+2} = (2l+3) ŝ_{l+1} - x ŝ_l`. -/
lemma freeS_add_two (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x * freeS (l + 2) x = (2 * l + 3) * freeS (l + 1) x - x * freeS l x := by
  simp only [freeS, besS_add_two]
  field_simp
  ring

lemma freeC_add_two (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x * freeC (l + 2) x = (2 * l + 3) * freeC (l + 1) x - x * freeC l x := by
  simp only [freeC, besC_add_two]
  field_simp
  ring

/-- The other form of the slope: `ŝ_l' = (l+1)/x ŝ_l - ŝ_{l+1}`. -/
lemma freeS'_eq (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    freeS' l x = (l + 1) / x * freeS l x - freeS (l + 1) x := by
  cases l with
  | zero =>
    have e : freeS (0 + 1) x = besS 1 x / x ^ 1 := rfl
    rw [e, besS_one, freeS_zero]
    simp only [freeS']
    field_simp
    push_cast
    ring
  | succ l =>
    have h := freeS_add_two l hx
    have : freeS (l + 2) x = ((2 * l + 3) * freeS (l + 1) x - x * freeS l x) / x := by
      rw [← h]; field_simp
    rw [freeS', show l + 1 + 1 = l + 2 by rfl, this]
    field_simp
    push_cast
    ring

lemma freeC'_eq (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    freeC' l x = (l + 1) / x * freeC l x - freeC (l + 1) x := by
  cases l with
  | zero =>
    have e : freeC (0 + 1) x = besC 1 x / x ^ 1 := rfl
    rw [e, besC_one, freeC_zero]
    simp only [freeC']
    field_simp
    push_cast
    ring
  | succ l =>
    have h := freeC_add_two l hx
    have : freeC (l + 2) x = ((2 * l + 3) * freeC (l + 1) x - x * freeC l x) / x := by
      rw [← h]; field_simp
    rw [freeC', show l + 1 + 1 = l + 2 by rfl, this]
    field_simp
    push_cast
    ring

/-- **The free radial equation** `f'' = (l(l+1)/x² - 1) f` for `ŝ_l`. -/
theorem hasDerivAt_freeS' (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (freeS' l) ((l * (l + 1) / x ^ 2 - 1) * freeS l x) x := by
  cases l with
  | zero =>
    refine (Real.hasDerivAt_cos x).congr_deriv ?_
    simp [freeS_zero]
  | succ l =>
    have h1 : HasDerivAt (fun x : ℝ => ((l : ℝ) + 1) / x) (-((l + 1) / x ^ 2)) x :=
      ((hasDerivAt_inv hx).const_mul ((l : ℝ) + 1)).congr_deriv (by field_simp)
    refine ((hasDerivAt_freeS l hx).sub (h1.mul (hasDerivAt_freeS (l + 1) hx))).congr_deriv ?_
    rw [freeS'_eq l hx]
    simp only [freeS']
    push_cast
    field_simp
    ring

/-- The same for `ĉ_l`. -/
theorem hasDerivAt_freeC' (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (freeC' l) ((l * (l + 1) / x ^ 2 - 1) * freeC l x) x := by
  cases l with
  | zero =>
    refine (Real.hasDerivAt_sin x).neg.congr_deriv ?_
    simp [freeC_zero]
  | succ l =>
    have h1 : HasDerivAt (fun x : ℝ => ((l : ℝ) + 1) / x) (-((l + 1) / x ^ 2)) x :=
      ((hasDerivAt_inv hx).const_mul ((l : ℝ) + 1)).congr_deriv (by field_simp)
    refine ((hasDerivAt_freeC l hx).sub (h1.mul (hasDerivAt_freeC (l + 1) hx))).congr_deriv ?_
    rw [freeC'_eq l hx]
    simp only [freeC']
    push_cast
    field_simp
    ring

/-- The two waves are independent: `ŝ ĉ' - ŝ' ĉ = -1`. -/
theorem freeS_mul_freeC'_sub (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    freeS l x * freeC' l x - freeS' l x * freeC l x = -1 := by
  induction l with
  | zero =>
    simp only [freeS_zero, freeC_zero, freeS', freeC']
    linarith [Real.sin_sq_add_cos_sq x]
  | succ l ih =>
    rw [freeS'_eq l hx, freeC'_eq l hx] at ih
    simp only [freeS', freeC']
    linear_combination ih

/-! ## C. Far away -/

/-- Values and slopes far away: the waves of `l` are those of `l - 1`, a quarter turn later. -/
lemma tendsto_free (l : ℕ) :
    (Tendsto (fun x => freeS l x - Real.sin (x - l * (Real.pi / 2))) atTop (𝓝 0) ∧
      Tendsto (fun x => freeS' l x - Real.cos (x - l * (Real.pi / 2))) atTop (𝓝 0)) ∧
    (Tendsto (fun x => freeC l x - Real.cos (x - l * (Real.pi / 2))) atTop (𝓝 0) ∧
      Tendsto (fun x => freeC' l x + Real.sin (x - l * (Real.pi / 2))) atTop (𝓝 0)) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- a wave close to a bounded one, divided by `x`, goes away
  have small : ∀ {f g : ℝ → ℝ} (c : ℝ), Tendsto (fun x => f x - g x) atTop (𝓝 0) →
      (∀ x, |g x| ≤ 1) → Tendsto (fun x => c / x * f x) atTop (𝓝 0) := fun {f g} c h hg => by
    have h1 : Tendsto (fun x : ℝ => x⁻¹ * g x) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun x : ℝ => |x⁻¹|) (fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg x)) (by simpa using hinv.abs)
    have h2 := ((hinv.mul h).add h1).const_mul c
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun x => ?_
    ring
  have ang : ∀ (l : ℕ) (x : ℝ), x - ((l + 1 : ℕ) : ℝ) * (Real.pi / 2) =
      x - l * (Real.pi / 2) - Real.pi / 2 := fun l x => by push_cast; ring
  induction l with
  | zero => simp [freeS_zero, freeC_zero, freeS', freeC']
  | succ l ih =>
    obtain ⟨⟨s1, s2⟩, c1, c2⟩ := ih
    have k1 := small ((l : ℝ) + 1) s1 fun x => Real.abs_sin_le_one _
    have k2 := small ((l : ℝ) + 1) c1 fun x => Real.abs_cos_le_one _
    have a1 : Tendsto (fun x => freeS (l + 1) x - Real.sin (x - ((l + 1 : ℕ) : ℝ) *
        (Real.pi / 2))) atTop (𝓝 0) := by
      have := k1.sub s2
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with x hx
      rw [ang, Real.sin_sub_pi_div_two, freeS'_eq l hx]
      ring
    have a2 : Tendsto (fun x => freeC (l + 1) x - Real.cos (x - ((l + 1 : ℕ) : ℝ) *
        (Real.pi / 2))) atTop (𝓝 0) := by
      have := k2.sub c2
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with x hx
      rw [ang, Real.cos_sub_pi_div_two, freeC'_eq l hx]
      ring
    have k3 := small ((l : ℝ) + 1) a1 fun x => Real.abs_sin_le_one _
    have k4 := small ((l : ℝ) + 1) a2 fun x => Real.abs_cos_le_one _
    refine ⟨⟨a1, ?_⟩, a2, ?_⟩
    · have := s1.sub k3
      rw [sub_zero] at this
      refine this.congr fun x => ?_
      rw [ang, Real.cos_sub_pi_div_two]
      simp only [freeS']
      ring
    · have := c1.sub k4
      rw [sub_zero] at this
      refine this.congr fun x => ?_
      rw [ang, Real.sin_sub_pi_div_two]
      simp only [freeC']
      ring

/-- **Far away `ŝ_l` is `sin(x - lπ/2)`.** -/
theorem tendsto_freeS (l : ℕ) :
    Tendsto (fun x => freeS l x - Real.sin (x - l * (Real.pi / 2))) atTop (𝓝 0) :=
  (tendsto_free l).1.1

/-- **Far away `ĉ_l` is `cos(x - lπ/2)`.** -/
theorem tendsto_freeC (l : ℕ) :
    Tendsto (fun x => freeC l x - Real.cos (x - l * (Real.pi / 2))) atTop (𝓝 0) :=
  (tendsto_free l).2.1

/-- Far away the slope of `ŝ_l` is `cos(x - lπ/2)`. -/
theorem tendsto_freeS' (l : ℕ) :
    Tendsto (fun x => freeS' l x - Real.cos (x - l * (Real.pi / 2))) atTop (𝓝 0) :=
  (tendsto_free l).1.2

/-- Far away the slope of `ĉ_l` is `-sin(x - lπ/2)`. -/
theorem tendsto_freeC' (l : ℕ) :
    Tendsto (fun x => freeC' l x + Real.sin (x - l * (Real.pi / 2))) atTop (𝓝 0) :=
  (tendsto_free l).2.2

/-! ## D. Sizes for `x ≤ 1` -/

/-- `0 ≤ S_l ≤ x^{2l+1}/(2l+1)!!`, and `l S_l ≤ x² S_{l-1}`. -/
lemma besS_bounds (l : ℕ) : ∀ x ∈ Icc (0 : ℝ) 1,
    0 ≤ besS l x ∧ besS l x ≤ x ^ (2 * l + 1) / ((2 * l + 1)‼ : ℕ) := by
  induction l with
  | zero =>
    intro x hx
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [Real.pi_gt_three])),
      by simpa [besS] using Real.sin_le hx.1⟩
  | succ l ih =>
    intro x hx
    have hf : (0 : ℝ) < ((2 * l + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
    have hs : ∀ t ∈ Icc 0 x, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
    refine ⟨intervalIntegral.integral_nonneg hx.1 fun t ht =>
      mul_nonneg ht.1 (ih t (hs t ht)).1, ?_⟩
    calc besS (l + 1) x ≤ ∫ t in (0 : ℝ)..x, t ^ (2 * l + 2) / ((2 * l + 1)‼ : ℕ) := by
          refine intervalIntegral.integral_mono_on hx.1
            ((continuous_id.mul (continuous_besS l)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun t : ℝ =>
              t ^ (2 * l + 2) / ((2 * l + 1)‼ : ℕ)).intervalIntegrable _ _) fun t ht => ?_
          refine (mul_le_mul_of_nonneg_left (ih t (hs t ht)).2 ht.1).trans (le_of_eq ?_)
          ring
      _ = _ := by
          rw [intervalIntegral.integral_div, integral_pow,
            show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, Nat.doubleFactorial]
          push_cast
          rw [zero_pow (by omega), sub_zero, div_div]
          congr 1
          ring

/-- `(l+1) S_l ≥ S_{l+1}` for `x ≤ 1`: the wave `ŝ_l` grows. -/
lemma besS_succ_le (l : ℕ) : ∀ x ∈ Icc (0 : ℝ) 1, besS (l + 1) x ≤ (l + 1) * besS l x := by
  induction l with
  | zero =>
    intro x hx
    rw [besS_one]
    have : 0 ≤ Real.cos x := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_gt_three])
    simpa [besS] using mul_nonneg hx.1 this
  | succ l ih =>
    intro x hx
    have hi : ∀ l, IntervalIntegrable (fun t => t * besS l t) volume 0 x := fun l =>
      (continuous_id.mul (continuous_besS l)).intervalIntegrable _ _
    calc besS (l + 2) x ≤ ∫ t in (0 : ℝ)..x, ((l : ℝ) + 1) * (t * besS l t) :=
          intervalIntegral.integral_mono_on hx.1 (hi _) ((hi l).const_mul _) fun t ht => by
            have := mul_le_mul_of_nonneg_left (ih t ⟨ht.1, ht.2.trans hx.2⟩) ht.1
            linarith
      _ = (l + 1) * besS (l + 1) x := by rw [intervalIntegral.integral_const_mul]; rfl
      _ ≤ _ := by
          have := (besS_bounds (l + 1) x hx).1
          push_cast
          nlinarith

/-- `(2l-1)!! ≤ C_l ≤ (3/2) (2l-1)!!`; here for `l + 1`. -/
lemma besC_bounds (l : ℕ) : ∀ x ∈ Icc (0 : ℝ) 1,
    ((2 * l + 1)‼ : ℕ) ≤ besC (l + 1) x ∧ besC (l + 1) x ≤ 3 / 2 * ((2 * l + 1)‼ : ℕ) ∧
      0 ≤ besC l x ∧ x ^ 2 * besC l x ≤ ((2 * l + 1)‼ : ℕ) := by
  -- one step
  have step : ∀ (l : ℕ) (B : ℝ), B ≤ ((2 * l + 1)‼ : ℕ) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ besC l x ∧ besC l x ≤ B) →
      ∀ x ∈ Icc (0 : ℝ) 1, ((2 * l + 1)‼ : ℕ) ≤ besC (l + 1) x ∧
        besC (l + 1) x ≤ 3 / 2 * ((2 * l + 1)‼ : ℕ) ∧
        0 ≤ besC l x ∧ x ^ 2 * besC l x ≤ ((2 * l + 1)‼ : ℕ) := by
    intro l B hB h x hx
    have hs : ∀ t ∈ Icc 0 x, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    have hB0 : 0 ≤ B := (h x hx).1.trans (h x hx).2
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..x, t * besC l t :=
      intervalIntegral.integral_nonneg hx.1 fun t ht => mul_nonneg ht.1 (h t (hs t ht)).1
    have h2 : ∫ t in (0 : ℝ)..x, t * besC l t ≤ ∫ t in (0 : ℝ)..x, t * B :=
      intervalIntegral.integral_mono_on hx.1
        ((continuous_id.mul (continuous_besC l)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => t * B).intervalIntegrable _ _) fun t ht =>
          mul_le_mul_of_nonneg_left (h t (hs t ht)).2 ht.1
    rw [intervalIntegral.integral_mul_const, integral_id] at h2
    have e : besC (l + 1) x = ((2 * l + 1)‼ : ℕ) + ∫ t in (0 : ℝ)..x, t * besC l t := rfl
    refine ⟨by rw [e]; linarith, by rw [e]; nlinarith, (h x hx).1, ?_⟩
    calc x ^ 2 * besC l x ≤ 1 * B := mul_le_mul hx2 (h x hx).2 (h x hx).1 zero_le_one
      _ ≤ _ := by linarith
  induction l with
  | zero =>
    refine step 0 1 (by simp) fun x hx => ⟨?_, Real.cos_le_one x⟩
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_gt_three])
  | succ l ih =>
    refine step (l + 1) (3 / 2 * ((2 * l + 1)‼ : ℕ)) ?_ fun x hx =>
      ⟨(Nat.cast_nonneg _).trans (ih x hx).1, (ih x hx).2.1⟩
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, Nat.doubleFactorial]
    push_cast
    have hf : (0 : ℝ) ≤ ((2 * l + 1)‼ : ℕ) := Nat.cast_nonneg _
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith [mul_nonneg hl hf]

section Sizes

variable {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
include hx hx1

lemma freeS_nonneg (l : ℕ) : 0 ≤ freeS l x :=
  div_nonneg (besS_bounds l x ⟨hx.le, hx1⟩).1 (by positivity)

/-- `ŝ_l ≤ x^{l+1}/(2l+1)!!`. -/
theorem freeS_le (l : ℕ) : freeS l x ≤ x ^ (l + 1) / ((2 * l + 1)‼ : ℕ) := by
  rw [freeS, div_le_iff₀ (by positivity)]
  refine (besS_bounds l x ⟨hx.le, hx1⟩).2.trans (le_of_eq ?_)
  rw [show 2 * l + 1 = l + 1 + l by ring, pow_add]
  ring

/-- `x ŝ_{l+1} ≤ (l+1) ŝ_l`. -/
lemma mul_freeS_succ_le (l : ℕ) : x * freeS (l + 1) x ≤ (l + 1) * freeS l x := by
  have h := besS_succ_le l x ⟨hx.le, hx1⟩
  have e : x * freeS (l + 1) x = besS (l + 1) x / x ^ l := by
    rw [freeS, pow_succ]; field_simp
  rw [e, freeS, ← mul_div_assoc]
  gcongr

/-- `ŝ_l` grows. -/
lemma freeS'_nonneg (l : ℕ) : 0 ≤ freeS' l x := by
  have h := mul_freeS_succ_le hx hx1 l
  rw [freeS'_eq l hx.ne', sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ hx]
  linarith

/-- Lower bound at the edge, for `l + 1` in place of `l`:
`max(P, l u) (2l-1)!! ≤ x^l (P ĉ_l - u x ĉ_l')` when `0 ≤ u ≤ P`. -/
lemma le_freeC_combination (l : ℕ) {u P : ℝ} (hu : 0 ≤ u) (hP : u ≤ P) :
    max P ((l + 1) * u) * ((2 * l + 1)‼ : ℕ) ≤
      x ^ (l + 1) * (P * freeC (l + 1) x - u * (x * freeC' (l + 1) x)) := by
  obtain ⟨h1, -, h3, h4⟩ := besC_bounds l x ⟨hx.le, hx1⟩
  have e : x ^ (l + 1) * (P * freeC (l + 1) x - u * (x * freeC' (l + 1) x)) =
      P * besC (l + 1) x + u * ((l + 1) * besC (l + 1) x - x ^ 2 * besC l x) := by
    simp only [freeC', freeC]
    field_simp
    ring
  rw [e]
  have hf : (0 : ℝ) ≤ ((2 * l + 1)‼ : ℕ) := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h1 (hu.trans hP)
  have h6 : (l : ℝ) * ((2 * l + 1)‼ : ℕ) ≤ (l + 1) * besC (l + 1) x - x ^ 2 * besC l x := by
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 hu
  have h8 := mul_le_mul_of_nonneg_right hP hf
  have h9 : 0 ≤ u * (l * ((2 * l + 1)‼ : ℕ)) := by positivity
  rcases max_cases P ((l + 1) * u) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Upper bound at the edge: `|u x ŝ_l' - P ŝ_l| ≤ max(P, l u) x^{l+1}/(2l+1)!!` when
`0 ≤ u ≤ P`. -/
lemma abs_freeS_combination_le (l : ℕ) {u P : ℝ} (hu : 0 ≤ u) (hP : u ≤ P) :
    |u * (x * freeS' l x) - P * freeS l x| ≤
      max P (l * u) * (x ^ (l + 1) / ((2 * l + 1)‼ : ℕ)) := by
  have h0 := freeS_nonneg hx hx1 l
  have h1 := freeS_le hx hx1 l
  have h2 := freeS'_nonneg hx hx1 l
  have h3 := mul_nonneg hu (mul_nonneg hx.le (freeS_nonneg hx hx1 (l + 1)))
  have e : x * freeS' l x = (l + 1) * freeS l x - x * freeS (l + 1) x := by
    rw [freeS'_eq l hx.ne']; field_simp
  have hm : max P (l * u) * freeS l x ≤ max P (l * u) * (x ^ (l + 1) / ((2 * l + 1)‼ : ℕ)) :=
    mul_le_mul_of_nonneg_left h1 (le_max_of_le_left (hu.trans hP))
  have h4 := mul_le_mul_of_nonneg_right (le_max_left P (l * u)) h0
  have h5 := mul_le_mul_of_nonneg_right (le_max_right P (l * u)) h0
  have h6 := mul_nonneg hu (mul_nonneg hx.le h2)
  have h7 := mul_le_mul_of_nonneg_right hP h0
  rw [abs_le]
  constructor
  · linarith
  · rw [e]; linarith

/-- **Matching at the edge**, for `l + 1` in place of `l`. A wave with the value `u` and the slope
`P/x` at `x ≤ 1`, with `u² ≤ uP`, has a part `ĉ_l` that is smaller than its part `ŝ_l` by the factor
`x^{2l+1}/((2l+1)!!(2l-1)!!)`. -/
theorem free_match_le (l : ℕ) {u P : ℝ} (h : u ^ 2 ≤ u * P) (h0 : u ≠ 0 ∨ P ≠ 0) :
    P * freeC (l + 1) x - u * (x * freeC' (l + 1) x) ≠ 0 ∧
      |u * (x * freeS' (l + 1) x) - P * freeS (l + 1) x| ≤
        x ^ (2 * l + 3) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) *
          |P * freeC (l + 1) x - u * (x * freeC' (l + 1) x)| := by
  have hf1 : (0 : ℝ) < ((2 * l + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hf3 : (0 : ℝ) < ((2 * l + 3)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  -- both signs are the same up to a factor
  have key : ∀ u P : ℝ, 0 ≤ u → u ≤ P → 0 < P →
      P * freeC (l + 1) x - u * (x * freeC' (l + 1) x) ≠ 0 ∧
        |u * (x * freeS' (l + 1) x) - P * freeS (l + 1) x| ≤
          x ^ (2 * l + 3) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) *
            |P * freeC (l + 1) x - u * (x * freeC' (l + 1) x)| := by
    intro u P hu hP hP0
    have b1 := le_freeC_combination hx hx1 l hu hP
    have b2 := abs_freeS_combination_le hx hx1 (l + 1) hu hP
    set c := P * freeC (l + 1) x - u * (x * freeC' (l + 1) x) with hc
    have hm : 0 < max P ((l + 1) * u) := lt_max_of_lt_left hP0
    have hxl : 0 < x ^ (l + 1) := by positivity
    have hc0 : 0 < c := (mul_pos_iff_of_pos_left hxl).1 ((mul_pos hm hf1).trans_le b1)
    refine ⟨hc0.ne', ?_⟩
    rw [abs_of_pos hc0]
    rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at b2
    push_cast at b2
    refine b2.trans ?_
    calc max P ((l + 1) * u) * (x ^ (l + 1 + 1) / ((2 * l + 3)‼ : ℕ))
        = max P ((l + 1) * u) * ((2 * l + 1)‼ : ℕ) *
            (x ^ (l + 2) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ))) := by
          field_simp
      _ ≤ x ^ (l + 1) * c * (x ^ (l + 2) / (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ))) :=
          mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = _ := by
          rw [show 2 * l + 3 = l + 1 + (l + 2) by ring, pow_add x (l + 1) (l + 2)]
          ring
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have h1 := key (-u) (-P) (by linarith) (by nlinarith) (by nlinarith)
    rw [show -P * freeC (l + 1) x - -u * (x * freeC' (l + 1) x) =
        -(P * freeC (l + 1) x - u * (x * freeC' (l + 1) x)) by ring,
      show -u * (x * freeS' (l + 1) x) - -P * freeS (l + 1) x =
        -(u * (x * freeS' (l + 1) x) - P * freeS (l + 1) x) by ring, abs_neg, abs_neg,
      neg_ne_zero] at h1
    exact h1
  · subst hu
    rcases lt_or_gt_of_ne (h0.resolve_left (not_not.2 rfl)) with hP | hP
    · have h1 := key 0 (-P) le_rfl (by linarith) (by linarith)
      simpa [abs_mul] using h1
    · exact key 0 P le_rfl hP.le hP
  · exact key u P hu.le (by nlinarith) (by nlinarith)

end Sizes

end PhyslibColdAtoms.Scattering
