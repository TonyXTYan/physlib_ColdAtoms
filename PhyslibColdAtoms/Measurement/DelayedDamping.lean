/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Damping that comes too late

## Overview

A feedback loop damps an amplitude with the gain `Γ`, but acts on what it saw a time `τ` ago:
`a'(t) = -Γ a(t - τ)`. A solution `a = e^{zt}` exists when `z + Γ e^{-zτ} = 0`. This equation has
infinitely many complex roots, and the loop is stable when all of them have a negative real part.

**The loop is stable exactly for `Γτ < π/2`.** At `Γτ = π/2` it oscillates for ever with a period of
four delays, and beyond it the oscillation grows.

## Key results

* `isMode_iff` : `e^{zt}` solves the equation if and only if `z + Γ e^{-zτ} = 0`.
* `re_neg` : for `0 < Γτ < π/2` every root has `Re z < 0`.
* `exists_growing` : for `Γτ > π/2` one has `Re z > 0`.
* `stable_iff` : both together, for `Γ, τ > 0`.
* `oscillates` : at `Γτ = π/2`, `z = iΓ` is a root.

The step from the roots to all solutions of the equation with delay is not taken here.

## References

* N. D. Hayes, *Roots of the transcendental equation associated with a certain difference-differential
  equation*, J. London Math. Soc. 25, 226 (1950).
-/

namespace PhyslibColdAtoms.DelayedDamping

open Real Set
open Complex (I)

variable {Γ τ : ℝ} {z : ℂ}

/-- The equation for the rates of a damping `Γ` that acts after the delay `τ`. -/
def IsRate (Γ τ : ℝ) (z : ℂ) : Prop := z + Γ * Complex.exp (-(z * τ)) = 0

/-- **The exponentials that solve `a'(t) = -Γ a(t - τ)`.** -/
theorem isMode_iff : (∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (z * t))
    (-(Γ * Complex.exp (z * (t - τ : ℝ)))) t) ↔ IsRate Γ τ z := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (z * t)) (Complex.exp (z * t) * z) t :=
    fun t => by
      have := ((hasDerivAt_id (t : ℂ)).const_mul z).cexp.comp_ofReal
      simpa using this
  have h2 : ∀ t : ℝ, Complex.exp (z * (t - τ : ℝ)) =
      Complex.exp (z * t) * Complex.exp (-(z * τ)) := fun t => by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  constructor
  · intro h
    have h3 := (h 0).unique (h1 0)
    rw [h2] at h3
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h3
    rw [IsRate, ← h3]
    ring
  · intro h t
    refine (h1 t).congr_deriv ?_
    rw [h2, show z = -(Γ * Complex.exp (-(z * τ))) from eq_neg_of_add_eq_zero_left h]
    rw [← show z = -(Γ * Complex.exp (-(z * τ))) from eq_neg_of_add_eq_zero_left h]
    ring

/-- Real and imaginary part. -/
theorem isRate_iff : IsRate Γ τ z ↔
    z.re = -(Γ * exp (-(z.re * τ)) * cos (z.im * τ)) ∧ z.im = Γ * exp (-(z.re * τ)) * sin (z.im * τ) := by
  have h1 : Complex.exp (-(z * τ)) =
      ⟨exp (-(z.re * τ)) * cos (z.im * τ), -(exp (-(z.re * τ)) * sin (z.im * τ))⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  rw [IsRate, h1, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

/-- **A short delay does no harm**: for `Γτ < π/2` every rate has a negative real part. -/
theorem re_neg (hΓ : 0 < Γ) (hτ : 0 < τ) (h : Γ * τ < π / 2) (hz : IsRate Γ τ z) : z.re < 0 := by
  by_contra hx
  push Not at hx
  obtain ⟨h1, h2⟩ := isRate_iff.1 hz
  have e1 : exp (-(z.re * τ)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have e2 := exp_pos (-(z.re * τ))
  have h3 : |z.im| ≤ Γ := by
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    calc Γ * exp (-(z.re * τ)) * |sin (z.im * τ)| ≤ Γ * 1 * 1 := by
          gcongr
          exact abs_sin_le_one _
      _ = Γ := by ring
  have h4 : |z.im * τ| < π / 2 := by
    rw [abs_mul, abs_of_pos hτ]
    nlinarith
  have h5 := cos_pos_of_mem_Ioo (abs_lt.1 h4)
  have : 0 < Γ * exp (-(z.re * τ)) * cos (z.im * τ) := by positivity
  linarith

/-- At `Γτ = π/2` the amplitude oscillates for ever, with a period of four delays. -/
theorem oscillates (h : Γ * τ = π / 2) : IsRate Γ τ (Γ * I) := by
  rw [isRate_iff]
  simp [h]

/-- **A longer delay makes the loop unstable**: for `Γτ > π/2` one rate has a positive real part. -/
theorem exists_growing (hτ : 0 < τ) (h : π / 2 < Γ * τ) : ∃ z, IsRate Γ τ z ∧ 0 < z.re := by
  -- with `y = Im z τ` in `(π/2, π)` the two parts give `Re z τ = -y cot y` and `Γτ = y e^{-y cot y}/sin y`
  set G : ℝ → ℝ := fun y => y * exp (-(y * cos y / sin y)) - Γ * τ * sin y with hG
  have hπ := pi_pos
  have hs : ∀ y ∈ Ico (π / 2) π, 0 < sin y := fun y hy => sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) hy.2
  -- a point near `π` where `G` is positive
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, π / 2 < b ∧ b < π ∧ 0 < G b := by
    have hΓ : 0 < Γ * τ := by linarith
    set s := min (1 / 2) (π / 4 / (Γ * τ)) with hsdef
    have s0 : 0 < s := by positivity
    have s1 : s ≤ 1 / 2 := min_le_left _ _
    have s2 : s * (Γ * τ) ≤ π / 4 := by
      rw [← le_div_iff₀ hΓ]
      exact min_le_right _ _
    refine ⟨π - s, by linarith [pi_gt_three], by linarith, ?_⟩
    have c1 : cos (π - s) < 0 := by
      rw [cos_pi_sub]
      have := cos_pos_of_mem_Ioo (x := s) ⟨by linarith, by linarith [pi_gt_three]⟩
      linarith
    have c2 : sin (π - s) ≤ s := by rw [sin_pi_sub]; exact sin_le s0.le
    have c3 : 0 < sin (π - s) := hs _ ⟨by linarith [pi_gt_three], by linarith⟩
    have c4 : 1 ≤ exp (-((π - s) * cos (π - s) / sin (π - s))) := by
      refine one_le_exp ?_
      rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [pi_gt_three]) c1.le) c3.le
    have c5 : Γ * τ * sin (π - s) ≤ π / 4 := by nlinarith
    have c6 : π - s ≤ (π - s) * exp (-((π - s) * cos (π - s) / sin (π - s))) :=
      le_mul_of_one_le_right (by linarith [pi_gt_three]) c4
    simp only [hG]
    linarith [pi_gt_three]
  have ha : G (π / 2) < 0 := by simp [hG]; linarith
  have hc : ContinuousOn G (Icc (π / 2) b) := by
    have : ∀ y ∈ Icc (π / 2) b, sin y ≠ 0 := fun y hy => (hs y ⟨hy.1, hy.2.trans_lt hb2⟩).ne'
    simp only [hG]
    exact (continuousOn_id.mul (((continuousOn_id.mul continuousOn_cos).div continuousOn_sin
      this).neg.rexp)).sub (continuousOn_const.mul continuousOn_sin)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hb1.le hc ⟨ha.le, hb3.le⟩
  have hy1 : π / 2 < y := lt_of_le_of_ne hy.1 fun e => by rw [← e] at hy0; linarith
  have hy2 : y < π := hy.2.trans_lt hb2
  have sy := hs y ⟨hy.1, hy2⟩
  have cy : cos y < 0 := cos_neg_of_pi_div_two_lt_of_lt hy1 (by linarith)
  have y0 : 0 < y := by linarith
  refine ⟨⟨-(y * cos y / sin y) / τ, y / τ⟩, ?_, ?_⟩
  · rw [isRate_iff]
    have e1 : -(y * cos y / sin y) / τ * τ = -(y * cos y / sin y) := div_mul_cancel₀ _ hτ.ne'
    have e2 : y / τ * τ = y := div_mul_cancel₀ _ hτ.ne'
    simp only [e1, e2, neg_neg]
    have hy3 : y * exp (-(y * cos y / sin y)) = Γ * τ * sin y := by
      simp only [hG] at hy0
      linarith
    have e3 : exp (-(y * cos y / sin y)) * exp (y * cos y / sin y) = 1 := by
      rw [← exp_add]; simp
    have hy4 : y = Γ * τ * sin y * exp (y * cos y / sin y) := by
      rw [← hy3, mul_assoc, e3, mul_one]
    have e4 : y / τ = Γ * exp (y * cos y / sin y) * sin y := by
      rw [div_eq_iff hτ.ne']
      linarith [hy4]
    refine ⟨?_, e4⟩
    have e5 : Γ * exp (y * cos y / sin y) = y / τ / sin y := by
      rw [eq_div_iff sy.ne', e4]
    rw [e5]
    ring
  · exact div_pos (neg_pos.2 (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg y0 cy) sy)) hτ

/-- **Hayes' criterion**: all rates have a negative real part exactly for `Γτ < π/2`. -/
theorem stable_iff (hΓ : 0 < Γ) (hτ : 0 < τ) : (∀ z, IsRate Γ τ z → z.re < 0) ↔ Γ * τ < π / 2 := by
  refine ⟨fun h => ?_, fun h z hz => re_neg hΓ hτ h hz⟩
  by_contra h1
  push Not at h1
  rcases h1.eq_or_lt with h2 | h2
  · simpa using h _ (oscillates h2.symm)
  · obtain ⟨z, hz, hz0⟩ := exists_growing hτ h2
    exact absurd (h z hz) (not_lt.2 hz0.le)

end PhyslibColdAtoms.DelayedDamping
