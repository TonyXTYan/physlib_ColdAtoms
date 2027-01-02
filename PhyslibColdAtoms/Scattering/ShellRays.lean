/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SphereRemainder

/-!
# A downward contour shift for the radial shell

## Overview

The integrand on the real band extends to an entire function. On each
vertical side the cubic zero of the shell polynomial contributes the
cube of the distance below the real axis. The kinetic phase produces
exponential decay there. Far below the band the horizontal integral
vanishes by a uniform exponential estimate.

## Key results

* `shellRay_real` identifies the real integrand and `shellRay_diff`
  gives complex differentiability everywhere.
* `shellRay_left` and `shellRay_right` bound the vertical sides.
* `shellRay_bottom` bounds the lower side uniformly in the wave number.

## Hypotheses

The displacement is at least 1 + r and the sine multiplier lies between
zero and one. The uniform horizontal estimate uses nonnegative r and
time at least 200. The analytic extension agrees with the polynomial
on the band, with no claim about the truncated packet outside it.
-/

namespace PhyslibColdAtoms.Scattering

open Set

/-- Entire extension of the integrand in the radial error on the band. -/
noncomputable def shellRay (s t m : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * ((t : ℂ) * z ^ 2 + s * z)) *
    (z * (64 * (z - 1 / 8) * (3 / 8 - z)) ^ 3 * Complex.sin (z * m))

/-- On the real axis the factorised cubic agrees with the shell polynomial. -/
theorem shellRay_real (s t m x : ℝ) :
    shellRay s t m x = reversePhase s t x * ((beamBase x * Real.sin (x * m) : ℝ) : ℂ) := by
  rw [shellRay, reversePhase, energyPhase, beamBase, ← Complex.exp_add]
  push_cast
  congr 2 <;> ring

/-- No poles are crossed by shifting the integral off the real band. -/
theorem shellRay_diff (s t m : ℝ) : Differentiable ℂ (shellRay s t m) := by
  unfold shellRay
  fun_prop

private lemma norm_down {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖(x : ℂ) - y * Complex.I‖ ≤ x + y := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hx, Real.norm_of_nonneg hy]

private lemma sin_down {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖Complex.sin ((x : ℂ) - y * Complex.I)‖ ≤ (x + y) * Real.exp y ∧
    ‖Complex.sin ((x : ℂ) - y * Complex.I)‖ ≤ Real.exp y := by
  have hc := (Real.cosh_pos y).le
  have hs : 0 ≤ Real.sinh y := by
    rw [Real.sinh_eq]
    linarith only [Real.exp_monotone (show -y ≤ y by linarith only [hy])]
  have h : ‖Complex.sin ((x : ℂ) - y * Complex.I)‖ ≤
      |Real.sin x| * Real.cosh y + Real.sinh y := by
    rw [Complex.sin_sub, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs, abs_of_nonneg hc]
    exact add_le_add le_rfl (mul_le_of_le_one_left hs (Real.abs_cos_le_one x))
  constructor
  · have hys : Real.sinh y ≤ y * Real.exp y := by
      have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * y)) (Real.exp_pos y).le
      rw [← Real.exp_add, show -2 * y + y = -y by ring] at h₁
      rw [Real.sinh_eq]
      linarith only [h₁]
    have hx' := (Real.abs_sin_le_abs (x := x)).trans_eq (abs_of_nonneg hx)
    have hc' : Real.cosh y ≤ Real.exp y := by linarith only [hs, Real.cosh_add_sinh y]
    rw [add_mul]
    exact h.trans (add_le_add (mul_le_mul hx' hc' hc hx) hys)
  · exact h.trans ((add_le_add (mul_le_of_le_one_left hc (Real.abs_sin_le_one x)) le_rfl).trans_eq
      (Real.cosh_add_sinh y))

private lemma sin_scaled {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : m ∈ Icc (0 : ℝ) 1) :
    ‖Complex.sin (((x : ℂ) - y * Complex.I) * m)‖ ≤ (x + y) * Real.exp y ∧
    ‖Complex.sin (((x : ℂ) - y * Complex.I) * m)‖ ≤ Real.exp y := by
  rw [show ((x : ℂ) - y * Complex.I) * m =
    ((x * m : ℝ) : ℂ) - ((y * m : ℝ) : ℂ) * Complex.I by push_cast; ring]
  obtain ⟨h₁, h₂⟩ := sin_down (mul_nonneg hx hm.1) (mul_nonneg hy hm.1)
  have ha := mul_le_of_le_one_right hx hm.2
  have hb := mul_le_of_le_one_right hy hm.2
  have he := Real.exp_monotone hb
  exact ⟨h₁.trans (mul_le_mul (add_le_add ha hb) he (Real.exp_pos _).le (add_nonneg hx hy)),
    h₂.trans he⟩

private lemma phase_norm (s t x y : ℝ) :
    ‖Complex.exp (-Complex.I * ((t : ℂ) * ((x : ℂ) - y * Complex.I) ^ 2 +
      s * ((x : ℂ) - y * Complex.I)))‖ = Real.exp (-(2 * t * x + s) * y) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private lemma ray_bound (s t m : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (1 / 8 : ℝ) (3 / 8)) (hy : 0 ≤ y) :
    ‖shellRay s t m ((x : ℂ) - y * Complex.I)‖ ≤
      Real.exp (-(2 * t * x + s) * y) *
        ((x + y) * (64 * (x - 1 / 8 + y) * (3 / 8 - x + y)) ^ 3 *
          ‖Complex.sin (((x : ℂ) - y * Complex.I) * m)‖) := by
  have h₀ := norm_down (by linarith only [hx.1] : 0 ≤ x) hy
  have hl : ‖(x : ℂ) - y * Complex.I - 1 / 8‖ ≤ x - 1 / 8 + y := by
    rw [show (x : ℂ) - y * Complex.I - 1 / 8 =
      ((x - 1 / 8 : ℝ) : ℂ) - y * Complex.I by push_cast; ring]
    exact norm_down (sub_nonneg.mpr hx.1) hy
  have hr : ‖3 / 8 - ((x : ℂ) - y * Complex.I)‖ ≤ 3 / 8 - x + y := by
    rw [show 3 / 8 - ((x : ℂ) - y * Complex.I) =
      ((3 / 8 - x : ℝ) : ℂ) + y * Complex.I by push_cast; ring]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hx.2), Real.norm_of_nonneg hy]
  rw [shellRay, norm_mul, phase_norm, norm_mul, norm_mul, norm_pow, norm_mul, norm_mul,
    show ‖(64 : ℂ)‖ = 64 by norm_num]
  have h₁ := (norm_nonneg _).trans hl
  have h₂ := (norm_nonneg _).trans hr
  have h₃ := (norm_nonneg _).trans h₀
  gcongr

variable {s t m r : ℝ} (hs : 1 + r ≤ s) (hm : m ∈ Icc (0 : ℝ) 1)

include hs hm

-- At either endpoint the vanishing factor is y. The other factor
-- has norm at most 1/4 + y. Choose c so that x + y ≤ x exp(cy).
private lemma vertical {x c : ℝ} (hx : x = 1 / 8 ∨ x = 3 / 8)
    (hc : 1 ≤ x * c) (y : ℝ) (hy : 0 ≤ y) :
    ‖shellRay s t m ((x : ℂ) - y * Complex.I)‖ ≤
      4096 * x ^ 2 * y ^ 3 * Real.exp (-(2 * t * x + r - (2 * c + 12)) * y) := by
  have hx' : x ∈ Icc (1 / 8 : ℝ) (3 / 8) := by rcases hx with rfl | rfl <;> norm_num
  have hx₀ : 0 ≤ x := by linarith only [hx'.1]
  have hz : x + y ≤ x * Real.exp (c * y) := by
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * y)) hx₀,
      mul_le_mul_of_nonneg_right hc hy]
  have hb : 64 * (x - 1 / 8 + y) * (3 / 8 - x + y) = 16 * y * (4 * y + 1) := by
    rcases hx with rfl | rfl <;> ring
  have hsin := (sin_scaled hx₀ hy hm).1.trans
    (mul_le_mul_of_nonneg_right hz (Real.exp_pos y).le)
  refine (ray_bound s t m hx' hy).trans ?_
  rw [hb]
  calc
    _ ≤ Real.exp (-(2 * t * x + (1 + r)) * y) *
        ((x * Real.exp (c * y)) * (16 * y * Real.exp (4 * y)) ^ 3 *
          ((x * Real.exp (c * y)) * Real.exp y)) := by
      have he := Real.add_one_le_exp (4 * y)
      gcongr
    _ = _ := by
      rw [show -(2 * t * x + r - (2 * c + 12)) * y =
        -(2 * t * x + (1 + r)) * y +
          (c * y + 4 * y + 4 * y + 4 * y + c * y + y) by ring]
      simp only [Real.exp_add]
      ring

/-- At the left edge the cubic zero and the two factors of 1/8
leave a prefactor of 64. -/
theorem shellRay_left (y : ℝ) (hy : 0 ≤ y) :
    ‖shellRay s t m (1 / 8 - y * Complex.I)‖ ≤
      64 * y ^ 3 * Real.exp (-(t / 4 + r - 28) * y) := by
  have h := vertical (t := t) hs hm (x := 1 / 8) (c := 8) (Or.inl rfl) (by norm_num) y hy
  push_cast at h
  convert h using 1
  ring_nf

/-- At the right edge the two factors of 3/8 increase the prefactor
to 576, while the faster phase improves the decay. -/
theorem shellRay_right (y : ℝ) (hy : 0 ≤ y) :
    ‖shellRay s t m (3 / 8 - y * Complex.I)‖ ≤
      576 * y ^ 3 * Real.exp (-(3 * t / 4 + r - 18) * y) := by
  have h := vertical (t := t) hs hm (x := 3 / 8) (c := 3) (Or.inr rfl) (by norm_num) y hy
  push_cast at h
  convert h using 1
  ring_nf

/-- The lower horizontal side decays uniformly in the wave number,
so that sending it downwards removes its contribution. -/
theorem shellRay_bottom (ht : 200 ≤ t) (hr : 0 ≤ r) (x : ℝ)
    (hx : x ∈ Icc (1 / 8 : ℝ) (3 / 8)) (y : ℝ) (hy : 0 ≤ y) :
    ‖shellRay s t m ((x : ℂ) - y * Complex.I)‖ ≤ Real.exp (-y) := by
  have hx₀ : 0 ≤ x := by linarith only [hx.1]
  have hz : x + y ≤ Real.exp y := by linarith only [hx.2, Real.add_one_le_exp y]
  have hsin := (sin_scaled hx₀ hy hm).2
  have hphase : 51 ≤ 2 * t * x + s := by
    linarith only [hs, hr, mul_le_mul ht hx.1 (by norm_num) (by linarith only [ht])]
  have hL := sub_nonneg.mpr hx.1
  have hR := sub_nonneg.mpr hx.2
  have hb : 64 * (x - 1 / 8 + y) * (3 / 8 - x + y) ≤ Real.exp (8 * y) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (8 * y)) 2)
    linarith only [sq_nonneg (8 * x - 2)]
  refine (ray_bound s t m hx hy).trans ?_
  calc
    _ ≤ Real.exp (-51 * y) * (Real.exp y * (Real.exp (8 * y) ^ 2) ^ 3 * Real.exp y) := by
      gcongr
    _ = _ := by
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

end PhyslibColdAtoms.Scattering
