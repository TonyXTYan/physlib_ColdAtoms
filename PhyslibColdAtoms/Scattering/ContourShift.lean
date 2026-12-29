/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SumIntegralExpDecay

/-!
# Shifting a finite band into the lower half-plane

## Overview

Close the band by a rectangle of depth T. The integral along its lower
edge tends to zero. The two vertical integrals are bounded by third
moments of exponential tails. Cubic vanishing at the band edges thus
gives inverse fourth powers of the respective decay rates.

## Key results

* `band_contour_le` bounds the norm of the integral along the original
  real band by the sum of the two edge contributions.

## Hypotheses

The integrand is entire. On each downward vertical edge it is bounded
by a nonnegative multiple of a cubic times a decaying exponential.
Across the band it decays uniformly at least as fast as exp(−T).
-/

namespace PhyslibColdAtoms.Scattering

open Complex (I)
open Filter MeasureTheory Set
open scoped Topology

private lemma band_edge_le {F : ℂ → ℂ} {x T A p : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hp : 0 < p) (h : ∀ y : ℝ, 0 ≤ y → ‖F (x - y * I)‖ ≤ A * y ^ 3 * Real.exp (-p * y)) :
    ‖I • (∫ y : ℝ in -T..0, F (x + y * I))‖ ≤ 6 * A / p ^ 4 := by
  have he : (∫ y : ℝ in -T..0, F (x + y * I)) = ∫ y : ℝ in 0..T, F (x - y * I) := by
    simpa only [neg_zero, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := T) (fun y : ℝ => F (x + y * I))).symm
  rw [norm_smul, Complex.norm_I, one_mul, he]
  refine (intervalIntegral.norm_integral_le_of_norm_le hT
    (g := fun y => A * (y ^ 3 * Real.exp (-(p * y)))) ?_ ?_).trans ?_
  · exact ae_of_all _ fun y hy => by simpa only [mul_assoc, neg_mul] using h y hy.1.le
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral_pow_mul_exp_neg_le (k := 3) hT hp) hA).trans_eq ?_
    norm_num [Nat.factorial]
    ring

/-- Shift the real interval downwards. Only the two endpoints contribute
to the bound after the lower edge tends to zero. -/
theorem band_contour_le {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    {a b A B p q : ℝ} (hab : a ≤ b) (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 < p) (hq : 0 < q)
    (hl : ∀ y : ℝ, 0 ≤ y → ‖F (a - y * I)‖ ≤ A * y ^ 3 * Real.exp (-p * y))
    (hr : ∀ y : ℝ, 0 ≤ y → ‖F (b - y * I)‖ ≤ B * y ^ 3 * Real.exp (-q * y))
    (hd : ∀ x ∈ Icc a b, ∀ y : ℝ, 0 ≤ y → ‖F (x - y * I)‖ ≤ Real.exp (-y)) :
    ‖∫ x : ℝ in a..b, F x‖ ≤ 6 * A / p ^ 4 + 6 * B / q ^ 4 := by
  have ht : Tendsto (fun T : ℝ => Real.exp (-T) * |b - a| + 6 * A / p ^ 4 + 6 * B / q ^ 4)
      atTop (𝓝 (6 * A / p ^ 4 + 6 * B / q ^ 4)) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const |b - a|).add_const
      (6 * A / p ^ 4)).add_const (6 * B / q ^ 4)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -T⟩ ⟨b, 0⟩
    hf.differentiableOn
  simp only [Complex.ofReal_neg, Complex.ofReal_zero, neg_mul, zero_mul, add_zero,
    ← sub_eq_add_neg] at hc
  rw [sub_add_eq_add_sub, sub_right_comm, sub_eq_zero] at hc
  have hd' : ‖∫ x : ℝ in a..b, F (x - T * I)‖ ≤ Real.exp (-T) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    exact hd x (Ioc_subset_Icc_self hx) T hT
  rw [← hc]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith only [hd', band_edge_le hT ha hp hl, band_edge_le hT hb hq hr]

end PhyslibColdAtoms.Scattering
