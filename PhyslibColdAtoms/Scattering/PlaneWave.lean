/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import PhyslibColdAtoms.Scattering.FreeWaves
import PhyslibColdAtoms.Scattering.Legendre

/-!
# The plane wave in partial waves

## Overview

Rayleigh's expansion of a plane wave,

`e^{ixt} = Σ_l (2l+1) i^l (ŝ_l(x)/x) P_l(t)` for `x > 0` and `|t| ≤ 1`,

with `ŝ_l(x)/x = j_l(x)` the spherical Bessel functions. The series is differentiated term by term:
the recurrences of `j_l` and `P_l` turn the slope of the sum into `it` times the sum, and at small
`x` only the term `l = 0` is left.

## Key results

* `abs_besS_le`, `abs_besC_le` : sizes of the free waves for every `x ≥ 0`, not only `x ≤ 1`.
* `summable_pow_div_doubleFactorial` : powers of `l` times `x^l/(2l+1)!!` are summable.
* `hasSum_planeWave` : Rayleigh's expansion.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Interval Nat

/-! ## A. Sizes for every `x ≥ 0` -/

lemma doubleFactorial_odd_succ (l : ℕ) :
    (((2 * (l + 1) + 1)‼ : ℕ) : ℝ) = (2 * l + 3) * ((2 * l + 1)‼ : ℕ) := by
  rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, Nat.doubleFactorial]
  push_cast
  ring

lemma doubleFactorial_odd_pos (l : ℕ) : (0 : ℝ) < ((2 * l + 1)‼ : ℕ) := by
  exact_mod_cast Nat.doubleFactorial_pos _

/-- `l! ≤ (2l+1)!!`. -/
lemma factorial_le_doubleFactorial (l : ℕ) : (l.factorial : ℝ) ≤ ((2 * l + 1)‼ : ℕ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [doubleFactorial_odd_succ, Nat.factorial_succ]
    push_cast
    have := doubleFactorial_odd_pos l
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    exact mul_le_mul (by linarith) ih (Nat.cast_nonneg _) (by linarith)

/-- `|x^l ŝ_l(x)| ≤ x^{2l+1}/(2l+1)!!` for every `x ≥ 0`. -/
lemma abs_besS_le (l : ℕ) : ∀ x : ℝ, 0 ≤ x →
    |besS l x| ≤ x ^ (2 * l + 1) / ((2 * l + 1)‼ : ℕ) := by
  induction l with
  | zero =>
    intro x hx
    simpa [besS, abs_of_nonneg hx] using Real.abs_sin_le_abs (x := x)
  | succ l ih =>
    intro x hx
    have h : ∀ t ∈ Ioc (0 : ℝ) x, ‖t * besS l t‖ ≤ t ^ (2 * l + 2) / ((2 * l + 1)‼ : ℕ) := by
      intro t ht
      rw [norm_mul, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs]
      calc t * |besS l t| ≤ t * (t ^ (2 * l + 1) / ((2 * l + 1)‼ : ℕ)) :=
            mul_le_mul_of_nonneg_left (ih t ht.1.le) ht.1.le
        _ = _ := by ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := x) (μ := volume)
      (f := fun t => t * besS l t) (g := fun t => t ^ (2 * l + 2) / ((2 * l + 1)‼ : ℕ))
      hx (Eventually.of_forall h) (((continuous_pow _).div_const _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_div, integral_pow] at h1
    refine h1.trans (le_of_eq ?_)
    have h2 := (doubleFactorial_odd_pos l).ne'
    rw [doubleFactorial_odd_succ]
    have : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    rw [show (2 * (l : ℝ) + 2 + 1) = 2 * l + 3 by ring, zero_pow (by omega),
      show 2 * l + 2 + 1 = 2 * (l + 1) + 1 by ring]
    field_simp
    ring

/-- The slope of `e^{x²/2}`. -/
private lemma hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
  refine (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv ?_
  push_cast
  ring

private lemma integral_mul_gauss (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t * Real.exp (t ^ 2 / 2) = Real.exp (x ^ 2 / 2) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_gauss t)
    ((by fun_prop : Continuous fun t : ℝ => t * Real.exp (t ^ 2 / 2)).intervalIntegrable _ _)]
  simp

/-- One step up: `x^{l+1}ĉ_{l+1}` stays within `B(e^{x²/2} - 1)` of `(2l+1)!!`. -/
private lemma besC_step {l : ℕ} {B : ℝ}
    (h : ∀ x : ℝ, 0 ≤ x → |besC l x| ≤ B * Real.exp (x ^ 2 / 2)) {x : ℝ} (hx : 0 ≤ x) :
    |besC (l + 1) x - ((2 * l + 1)‼ : ℕ)| ≤ B * (Real.exp (x ^ 2 / 2) - 1) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := x) (μ := volume)
      (f := fun t => t * besC l t) (g := fun t => B * (t * Real.exp (t ^ 2 / 2)))
      hx (Eventually.of_forall fun t ht => by
        rw [norm_mul, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs]
        calc t * |besC l t| ≤ t * (B * Real.exp (t ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (h t ht.1.le) ht.1.le
          _ = _ := by ring)
      ((by fun_prop : Continuous fun t : ℝ => B * (t * Real.exp (t ^ 2 / 2))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, integral_mul_gauss] at h1
  simpa [besC] using h1

/-- `|x^{l+1} ĉ_{l+1}(x)| ≤ (2l+1)!! e^{x²/2}` for every `x ≥ 0`. -/
lemma abs_besC_succ_le (l : ℕ) : ∀ x : ℝ, 0 ≤ x →
    |besC (l + 1) x| ≤ ((2 * l + 1)‼ : ℕ) * Real.exp (x ^ 2 / 2) := by
  have step : ∀ (l : ℕ) (B : ℝ), B ≤ ((2 * l + 1)‼ : ℕ) →
      (∀ x : ℝ, 0 ≤ x → |besC l x| ≤ B * Real.exp (x ^ 2 / 2)) → ∀ x : ℝ, 0 ≤ x →
      |besC (l + 1) x| ≤ ((2 * l + 1)‼ : ℕ) * Real.exp (x ^ 2 / 2) := by
    intro l B hB h x hx
    have h1 := abs_le.1 (besC_step h hx)
    have h2 : 0 ≤ Real.exp (x ^ 2 / 2) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    have h3 := mul_le_mul_of_nonneg_right hB h2
    have h4 := (doubleFactorial_odd_pos l).le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  induction l with
  | zero =>
    refine step 0 1 (by simp) fun x _ => ?_
    have : |besC 0 x| ≤ 1 := Real.abs_cos_le_one x
    linarith [Real.one_le_exp (x := x ^ 2 / 2) (by positivity)]
  | succ l ih =>
    refine step (l + 1) _ ?_ ih
    rw [doubleFactorial_odd_succ]
    nlinarith [doubleFactorial_odd_pos l, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- From some `l` on, `½(2l+3)!! ≤ x^{l+2} ĉ_{l+2}(x)` for all `x` up to `X`. -/
lemma besC_ge {l : ℕ} {x : ℝ} (hx : 0 ≤ x) (hl : Real.exp (x ^ 2 / 2) ≤ l) :
    ((2 * l + 3)‼ : ℕ) / 2 ≤ besC (l + 2) x := by
  have h1 := (abs_le.1 (besC_step (abs_besC_succ_le l) hx)).1
  rw [doubleFactorial_odd_succ] at h1
  rw [show 2 * l + 3 = 2 * (l + 1) + 1 by ring, doubleFactorial_odd_succ]
  nlinarith [doubleFactorial_odd_pos l]

/-! ## B. Summable bounds -/

/-- Powers of `l` times `x^l/(2l+1)!!` are summable. -/
lemma summable_pow_div_doubleFactorial (p : ℕ) (x : ℝ) :
    Summable fun l : ℕ => ((l : ℝ) + 1) ^ p * (x ^ l / ((2 * l + 1)‼ : ℕ)) := by
  -- `(l+1)^p ≤ C 2^l`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ) + 1) ^ p ≤ C * 2 ^ l := by
    have h : Tendsto (fun l : ℕ => ((l : ℝ)) ^ p / 2 ^ l) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt p (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨C, hC⟩ := ((tendsto_add_atTop_iff_nat 1).2 h).bddAbove_range
    refine ⟨2 * C, fun l => ?_⟩
    have := hC ⟨l, rfl⟩
    simp only at this
    rw [div_le_iff₀ (by positivity), pow_succ] at this
    push_cast at this
    linarith
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * |x|)).mul_left C) fun l => ?_
  have h1 := doubleFactorial_odd_pos l
  have h2 : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [norm_mul, norm_div, norm_pow, norm_pow, Real.norm_of_nonneg h1.le,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1), Real.norm_eq_abs]
  have hC0 : 0 ≤ C * 2 ^ l := le_trans (by positivity) (hC l)
  calc ((l : ℝ) + 1) ^ p * (|x| ^ l / ((2 * l + 1)‼ : ℕ))
      ≤ C * 2 ^ l * (|x| ^ l / l.factorial) := by
        gcongr
        exacts [hC l, by exact_mod_cast factorial_le_doubleFactorial l]
    _ = _ := by rw [mul_pow]; ring

/-! ## C. The spherical Bessel functions -/

/-- `j_l(x) = ŝ_l(x)/x`. -/
noncomputable def sphBessel (l : ℕ) (x : ℝ) : ℝ := freeS l x / x

lemma abs_sphBessel_le (l : ℕ) {x : ℝ} (hx : 0 < x) :
    |sphBessel l x| ≤ x ^ l / ((2 * l + 1)‼ : ℕ) := by
  have h := doubleFactorial_odd_pos l
  rw [sphBessel, freeS, div_div, abs_div, abs_of_pos (by positivity : 0 < x ^ l * x),
    div_le_iff₀ (by positivity)]
  refine (abs_besS_le l x hx.le).trans (le_of_eq ?_)
  rw [show 2 * l + 1 = l + (l + 1) by ring, pow_add, pow_succ]
  ring

/-- `(2l+1) j_l' = l j_{l-1} - (l+1) j_{l+1}`. -/
lemma hasDerivAt_sphBessel (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sphBessel l)
      ((l * sphBessel (l - 1) x - (l + 1) * sphBessel (l + 1) x) / (2 * l + 1)) x := by
  refine ((hasDerivAt_freeS l hx).div (hasDerivAt_id x) hx).congr_deriv ?_
  have h0 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  cases l with
  | zero =>
    rw [freeS'_eq 0 hx]
    simp only [sphBessel, id, Nat.cast_zero]
    field_simp
    ring
  | succ l =>
    have h1 := freeS_add_two l hx
    have h2 := freeS'_eq (l + 1) hx
    have h3 : freeS (l + 2) x = ((2 * l + 3) * freeS (l + 1) x - x * freeS l x) / x := by
      rw [← h1]; field_simp
    rw [h2]
    simp only [sphBessel, id, Nat.add_sub_cancel, show l + 1 + 1 = l + 2 from rfl, h3]
    push_cast at h0 ⊢
    field_simp
    ring

/-! ## D. Rayleigh's expansion -/

section Rayleigh

variable (t : ℝ)

/-- One term of the expansion, `(2l+1) i^l j_l(x) P_l(t)`. -/
noncomputable def planeTerm (l : ℕ) (x : ℝ) : ℂ :=
  (2 * l + 1) * Complex.I ^ l * (sphBessel l x * legendre l t : ℝ)

/-- Its slope. -/
noncomputable def planeTerm' (l : ℕ) (x : ℝ) : ℂ :=
  Complex.I ^ l * ((l * sphBessel (l - 1) x - (l + 1) * sphBessel (l + 1) x) * legendre l t : ℝ)

lemma hasDerivAt_planeTerm (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (planeTerm t l) (planeTerm' t l x) x := by
  refine ((((hasDerivAt_sphBessel l hx).mul_const (legendre l t)).ofReal_comp).const_mul
    ((2 * l + 1) * Complex.I ^ l : ℂ)).congr_deriv ?_
  have h0 : (2 * (l : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (l : ℝ) + 1) ≠ 0)
  rw [planeTerm']
  push_cast
  field_simp

variable {t} (ht : |t| ≤ 1)
include ht

lemma norm_planeTerm_le (l : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖planeTerm t l x‖ ≤ 2 * (((l : ℝ) + 1) ^ 1 * (x ^ l / ((2 * l + 1)‼ : ℕ))) := by
  have h1 := abs_sphBessel_le l hx
  have h2 := abs_legendre_le_one l ht
  have h3 : ‖(2 * (l : ℂ) + 1)‖ = 2 * l + 1 := by
    rw [show (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [planeTerm, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, h3,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h4 := doubleFactorial_odd_pos l
  calc (2 * l + 1 : ℝ) * (|sphBessel l x| * |legendre l t|)
      ≤ (2 * (l + 1)) * (x ^ l / ((2 * l + 1)‼ : ℕ) * 1) := by gcongr; linarith
    _ = _ := by ring

lemma summable_planeTerm {x : ℝ} (hx : 0 < x) : Summable fun l => planeTerm t l x :=
  .of_norm_bounded ((summable_pow_div_doubleFactorial 1 x).mul_left 2) fun l =>
    norm_planeTerm_le ht l hx

lemma norm_planeTerm'_le (l : ℕ) {x X : ℝ} (hx : 0 < x) (hX : x ≤ X) (h1 : 1 ≤ X) :
    ‖planeTerm' t l x‖ ≤ (2 * X + 2) * (((l : ℝ) + 1) ^ 2 * (X ^ l / ((2 * l + 1)‼ : ℕ))) := by
  have h2 := abs_legendre_le_one l ht
  have hX0 : 0 < X := hx.trans_le hX
  have hd := doubleFactorial_odd_pos l
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set b := X ^ l / ((2 * l + 1)‼ : ℕ) with hb
  have hb0 : 0 < b := by positivity
  have a1 : |sphBessel (l + 1) x| ≤ X * b := by
    refine (abs_sphBessel_le (l + 1) hx).trans ?_
    rw [doubleFactorial_odd_succ, hb, mul_div, ← pow_succ']
    gcongr
    nlinarith
  have a2 : l * |sphBessel (l - 1) x| ≤ l * (2 * (l + 1) * b) := by
    cases l with
    | zero => simp
    | succ l =>
      refine mul_le_mul_of_nonneg_left ((abs_sphBessel_le _ hx).trans ?_) hl
      have hd' := doubleFactorial_odd_pos l
      rw [Nat.add_sub_cancel, hb, doubleFactorial_odd_succ, pow_succ, mul_div, div_le_div_iff₀
        hd' (by positivity)]
      have h5 : x ^ l ≤ X ^ l := pow_le_pow_left₀ hx.le hX l
      have h6 : X ^ l ≤ X ^ l * X := le_mul_of_one_le_right (by positivity) h1
      push_cast
      have h7 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      calc x ^ l * ((2 * l + 3) * ((2 * l + 1)‼ : ℕ))
          ≤ (X ^ l * X) * ((2 * (l + 1 + 1)) * ((2 * l + 1)‼ : ℕ)) := by
            gcongr
            · exact h5.trans h6
            · linarith
        _ = _ := by ring
  rw [planeTerm', norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  calc |l * sphBessel (l - 1) x - (l + 1) * sphBessel (l + 1) x| * |legendre l t|
      ≤ (l * |sphBessel (l - 1) x| + (l + 1) * |sphBessel (l + 1) x|) * 1 := by
        gcongr
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1)]
    _ ≤ l * (2 * (l + 1) * b) + (l + 1) * (X * b) := by rw [mul_one]; gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hl hb0.le, mul_nonneg (mul_nonneg hl hl) (mul_nonneg hX0.le hb0.le), mul_nonneg hl (mul_nonneg hX0.le hb0.le)]

/-- The slope of the sum is `it` times the sum. -/
lemma tsum_planeTerm' {x : ℝ} (hx : 0 < x) :
    ∑' l, planeTerm' t l x = Complex.I * t * ∑' l, planeTerm t l x := by
  have hs := summable_planeTerm ht hx
  -- the two halves of the slope
  set a : ℕ → ℂ := fun l => Complex.I ^ (l + 1) * ((l + 1) * sphBessel l x * legendre (l + 1) t : ℝ)
  set b : ℕ → ℂ := fun l => Complex.I ^ (l + 1) * (l * sphBessel l x * legendre (l - 1) t : ℝ)
  have hab : ∀ l, a l + b l = Complex.I * t * planeTerm t l x := by
    intro l
    have h : (l + 1) * legendre (l + 1) t + l * legendre (l - 1) t = (2 * l + 1) * t * legendre l t := by
      cases l with
      | zero => simp
      | succ l =>
        have := legendre_add_two l t
        rw [Nat.add_sub_cancel]
        push_cast
        rw [show l + 1 + 1 = l + 2 from rfl]
        linarith
    have h' : ((l + 1) * sphBessel l x * legendre (l + 1) t : ℝ) + (l * sphBessel l x * legendre (l - 1) t : ℝ) =
      (2 * l + 1) * t * (sphBessel l x * legendre l t) := by linear_combination sphBessel l x * h
    simp only [a, b, planeTerm]
    rw [← mul_add, ← Complex.ofReal_add, h']
    push_cast
    ring
  have bound : ∀ (c : ℝ) (m l : ℕ), |c| ≤ l + 1 →
      ‖Complex.I ^ (l + 1) * ((c * sphBessel l x * legendre m t : ℝ) : ℂ)‖ ≤
        ((l : ℝ) + 1) ^ 1 * (x ^ l / ((2 * l + 1)‼ : ℕ)) := by
    intro c m l hc
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, pow_one]
    have h4 := doubleFactorial_odd_pos l
    calc |c| * |sphBessel l x| * |legendre m t| ≤ (l + 1) * (x ^ l / ((2 * l + 1)‼ : ℕ)) * 1 := by
          gcongr
          exacts [abs_sphBessel_le l hx, abs_legendre_le_one m ht]
      _ = _ := mul_one _
  have ha : Summable a := .of_norm_bounded (summable_pow_div_doubleFactorial 1 x) fun l =>
    bound _ _ l (by rw [abs_of_nonneg (by positivity)])
  have hb : Summable b := .of_norm_bounded (summable_pow_div_doubleFactorial 1 x) fun l =>
    bound _ _ l (by rw [abs_of_nonneg (by positivity)]; linarith)
  -- shift both
  set α : ℕ → ℂ := fun l => Complex.I ^ l * (l * sphBessel (l - 1) x * legendre l t : ℝ)
  set β : ℕ → ℂ := fun l => Complex.I ^ l * (-((l + 1) * sphBessel (l + 1) x * legendre l t) : ℝ)
  have hα : HasSum α (∑' l, a l) := by
    have h : HasSum (fun l => α (l + 1)) (∑' l, a l) := by
      refine ha.hasSum.congr_fun ?_
      intro l
      simp only [α, a, Nat.add_sub_cancel]
      push_cast
      rfl
    have := (hasSum_nat_add_iff (f := α) 1).1 h
    simpa [α] using this
  have hβ : HasSum β (∑' l, b l) := by
    have := (hasSum_nat_add_iff' (f := b) 1).2 hb.hasSum
    simp only [Finset.range_one, Finset.sum_singleton] at this
    have h0 : b 0 = 0 := by simp [b]
    rw [h0, sub_zero] at this
    refine this.congr_fun fun l => ?_
    simp only [β, b, Nat.add_sub_cancel]
    rw [pow_succ, pow_succ, mul_assoc (Complex.I ^ l), Complex.I_mul_I]
    push_cast
    ring
  have h1 : ∀ l, planeTerm' t l x = α l + β l := by
    intro l
    simp only [planeTerm', α, β]
    push_cast
    ring
  rw [tsum_congr h1, (hα.add hβ).tsum_eq, ← ha.tsum_add hb, tsum_congr hab, tsum_mul_left]

/-- At small `x` only the term `l = 0` is left. -/
lemma tendsto_tsum_planeTerm : Tendsto (fun x => ∑' l, planeTerm t l x) (𝓝[>] 0) (𝓝 1) := by
  set S : ℝ → ℂ := fun x => ∑' l, planeTerm t l x
  set K : ℝ := ∑' l : ℕ, 2 * (((l : ℝ) + 1) ^ 1 * ((1 : ℝ) ^ l / ((2 * l + 1)‼ : ℕ)))
  have hK := (summable_pow_div_doubleFactorial 1 1).mul_left 2
  have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖S y - (Real.sinc y : ℂ)‖ ≤ y * K := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    have hs := summable_planeTerm ht hy.1
    have e0 : planeTerm t 0 y = (Real.sinc y : ℂ) := by
      simp [planeTerm, sphBessel, freeS_zero, Real.sinc_of_ne_zero hy.1.ne']
    have e1 : S y - (Real.sinc y : ℂ) = ∑' l, planeTerm t (l + 1) y := by
      simp only [S]
      rw [hs.tsum_eq_zero_add, e0]
      ring
    have hK' := (summable_nat_add_iff 1).2 hK
    rw [e1, ← tsum_mul_left]
    refine (tsum_of_norm_bounded ((hK'.mul_left y).hasSum) fun l => ?_).trans ?_
    · refine (norm_planeTerm_le ht (l + 1) hy.1).trans ?_
      have := doubleFactorial_odd_pos (l + 1)
      have h2 : y ^ (l + 1) ≤ y * 1 ^ (l + 1) := by
        rw [pow_succ', one_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ hy.1.le hy.2.le) hy.1.le
      calc 2 * ((((l + 1 : ℕ) : ℝ) + 1) ^ 1 * (y ^ (l + 1) / ((2 * (l + 1) + 1)‼ : ℕ)))
          ≤ 2 * ((((l + 1 : ℕ) : ℝ) + 1) ^ 1 * (y * 1 ^ (l + 1) / ((2 * (l + 1) + 1)‼ : ℕ))) := by
            gcongr
        _ = _ := by ring
    · rw [(hK.mul_left y).tsum_eq_zero_add]
      refine le_add_of_nonneg_left ?_
      have := hy.1
      positivity
  have h2 : Tendsto (fun y : ℝ => y * K) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => y * K) (𝓝 0) (𝓝 (0 * K)) := tendsto_id.mul_const K
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun y : ℝ => (Real.sinc y : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have := (Complex.continuous_ofReal.comp Real.continuous_sinc).tendsto 0
    simp only [Function.comp, Real.sinc_zero, Complex.ofReal_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 := (squeeze_zero_norm' h1 h2).add h3
  simpa using h4

/-- **Rayleigh's expansion**: `e^{ixt} = Σ_l (2l+1) i^l j_l(x) P_l(t)` for `x > 0`, `|t| ≤ 1`. -/
theorem hasSum_planeWave {x : ℝ} (hx : 0 < x) :
    HasSum (fun l => planeTerm t l x) (Complex.exp (Complex.I * (x * t : ℝ))) := by
  set S : ℝ → ℂ := fun x => ∑' l, planeTerm t l x
  have hS : ∀ y, 0 < y → HasDerivAt S (Complex.I * t * S y) y := by
    intro y hy
    have h := hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 (y + 1)) (y₀ := y) (y := y)
      ((summable_pow_div_doubleFactorial 2 (y + 1)).mul_left (2 * (y + 1) + 2)) isOpen_Ioo
      isPreconnected_Ioo (fun l z hz => hasDerivAt_planeTerm t l hz.1.ne')
      (fun l z hz => norm_planeTerm'_le ht l hz.1 hz.2.le (by linarith)) ⟨hy, by linarith⟩
      (summable_planeTerm ht hy) ⟨hy, by linarith⟩
    rwa [tsum_planeTerm' ht hy] at h
  -- the sum times `e^{-ixt}` is constant
  set F : ℝ → ℂ := fun x => S x * Complex.exp (-(Complex.I * (x * t : ℝ)))
  have hF : ∀ y, 0 < y → HasDerivAt F 0 y := by
    intro y hy
    have e : HasDerivAt (fun x : ℝ => Complex.exp (-(Complex.I * (x * t : ℝ))))
        (Complex.exp (-(Complex.I * (y * t : ℝ))) * -(Complex.I * t)) y := by
      refine HasDerivAt.cexp ?_
      refine (((hasDerivAt_id y).mul_const t).ofReal_comp.const_mul Complex.I).neg.congr_deriv ?_
      simp
    refine ((hS y hy).mul e).congr_deriv ?_
    ring
  have hconst : ∀ y ∈ Ioi (0 : ℝ), F y = F x := fun y hy =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z (hz : 0 < z) => (hF z hz).differentiableAt.differentiableWithinAt)
      (fun z (hz : 0 < z) => (hF z hz).deriv) hy hx
  have hlimF : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => Complex.exp (-(Complex.I * (x * t : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun x : ℝ => Complex.exp (-(Complex.I * (x * t : ℝ))) := by fun_prop
      have := this.tendsto 0
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := (tendsto_tsum_planeTerm ht).mul h
    rw [mul_one] at h2
    exact h2
  have hF1 : F x = 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlimF
    filter_upwards [self_mem_nhdsWithin] with y hy using (hconst y hy).symm
  have hSx : S x = Complex.exp (Complex.I * (x * t : ℝ)) := by
    have h : S x * Complex.exp (-(Complex.I * (x * t : ℝ))) = 1 := hF1
    rw [Complex.exp_neg, ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _), one_mul] at h
    exact h
  rw [← hSx]
  exact (summable_planeTerm ht hx).hasSum

end Rayleigh

end PhyslibColdAtoms.Scattering
