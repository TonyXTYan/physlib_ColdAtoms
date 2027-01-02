/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BoxRate

/-!
# Variation of the collision probability with wave vector transfer

## Overview

A transfer Q changes the relative wave vector from K to K + Q. To compare
a sum over discrete transfers with an integral, we need to know how much
the leading probability can vary across one cell of the reciprocal lattice.

The square of the sinc function has Lipschitz constant one. This follows
by writing sinc as an average of cosines. On the ball of transfers of radius R
the outgoing wave number is at most ‖K‖ + R. Combining these two bounds gives
a Lipschitz constant proportional to t³ (‖K‖ + R) for the probability.

## Key results

* `probability_lipschitz` bounds the change between any two transfers in the ball.
* `probability_zero_norm` evaluates the term omitted from the sum at zero transfer.
* `integrable_probability_transfer` proves integrability over all transfers.

## Hypotheses

The kernel is the squared first-order amplitude for a distinguishable pair
with constant real contact matrix element g. The slope bound assumes positive
reduced mass, observation time and radius. It includes the elastic energy shell.
The value at zero transfer describes the kernel alone. The survival probability
would also involve the incident amplitude.
-/

namespace PhyslibColdAtoms.Scattering.RelativeStates

open Bogoliubov (kinetic)
open Constants MeasureTheory Real
open PhyslibQuantumMechanics.Dynamics.Transitions

noncomputable section

variable {μ t R : ℝ}

/-- Averaging the cosine gives the sinc function, including its value at zero. -/
private lemma sinc_average (x : ℝ) :
    sinc x = ∫ s in (0 : ℝ)..1, cos (s * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx, intervalIntegral.integral_comp_mul_right cos hx, zero_mul,
      one_mul, integral_cos, sin_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The factor of two from squaring cancels the mean of s over the unit interval. -/
private lemma sinc_sq_lipschitz (x y : ℝ) : |sinc x ^ 2 - sinc y ^ 2| ≤ |x - y| := by
  have hi (u : ℝ) : IntervalIntegrable (fun s => cos (s * u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h : |sinc x - sinc y| ≤ |x - y| / 2 := by
    rw [sinc_average x, sinc_average y, ← intervalIntegral.integral_sub (hi x) (hi y)]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    calc
      _ ≤ ∫ s in (0 : ℝ)..1, s * |x - y| := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
        exact (abs_cos_sub_cos_le _ _).trans_eq (by
          rw [← mul_sub, abs_mul, abs_of_nonneg hs.1])
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
  have hs : |sinc x + sinc y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [abs_sinc_le_one x, abs_sinc_le_one y])
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul hs h (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The wave numbers at both transfers are at most the incident wave number plus R. -/
private lemma outgoing_sq_sub_le (hR : 0 < R) (K x y : Space3) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |‖K + x‖ ^ 2 - ‖K + y‖ ^ 2| ≤ 2 * (‖K‖ + R) * ‖x - y‖ := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hs : ‖K + x‖ + ‖K + y‖ ≤ 2 * (‖K‖ + R) := by
    linarith only [norm_add_le K x, norm_add_le K y, hx, hy]
  have hd : |‖K + x‖ - ‖K + y‖| ≤ ‖x - y‖ := by
    simpa only [add_sub_add_left_eq_sub] using abs_norm_sub_norm_le (K + x) (K + y)
  exact mul_le_mul hs hd (abs_nonneg _) (by positivity)

/-- A Lipschitz constant for the leading probability on the transfer ball of
radius R. It grows cubically with observation time and linearly with R. -/
def kernelSlope (μ : ℝ) (K : Space3) (g t R : ℝ) : ℝ :=
  g ^ 2 * t ^ 3 * (‖K‖ + R) / (2 * μ * ℏ)

/-- The slope bound is nonnegative for either sign of the contact matrix element. -/
theorem kernelSlope_nonneg (hμ : 0 < μ) (K : Space3) (g : ℝ) (ht : 0 < t) (hR : 0 < R) :
    0 ≤ kernelSlope μ K g t R := by
  have := ℏ_pos
  unfold kernelSlope
  positivity

/-- **Variation over a bounded set of transfers.** For positive mass, time
and radius this controls the difference between the leading probabilities at
any two points of the closed ball, even at a vanishing energy gap. -/
theorem probability_lipschitz (hμ : 0 < μ) (K : Space3) (g : ℝ) (ht : 0 < t) (hR : 0 < R)
    (x y : Space3) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖probability μ K g t x - probability μ K g t y‖ ≤ kernelSlope μ K g t R * ‖x - y‖ := by
  have := ℏ_pos
  let u (Q : Space3) := (kinetic μ ‖K + Q‖ - kinetic μ ‖K‖) * t / (2 * ℏ)
  have hu : u x - u y = ℏ * t / (4 * μ) * (‖K + x‖ ^ 2 - ‖K + y‖ ^ 2) := by
    unfold u kinetic
    field_simp
    ring
  rw [probability_eq, probability_eq, firstProbability, firstProbability,
    ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 2 * (t / ℏ) ^ 2)]
  calc
    _ ≤ g ^ 2 * (t / ℏ) ^ 2 * |u x - u y| :=
      mul_le_mul_of_nonneg_left (sinc_sq_lipschitz _ _) (by positivity)
    _ ≤ g ^ 2 * (t / ℏ) ^ 2 * (ℏ * t / (4 * μ) * (2 * (‖K‖ + R) * ‖x - y‖)) := by
      rw [hu, abs_mul, abs_of_pos (by positivity : 0 < ℏ * t / (4 * μ))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (outgoing_sq_sub_le hR K x y hx hy) (by positivity))
        (by positivity)
    _ = _ := by
      unfold kernelSlope
      field_simp
      ring

/-- The forward channel has zero energy gap. Its value gives the contribution
at the origin before that channel is omitted from a transfer sum. -/
theorem probability_zero_norm (μ : ℝ) (K : Space3) (g t : ℝ) :
    ‖probability μ K g t 0‖ = g ^ 2 * (t / ℏ) ^ 2 := by
  rw [probability_eq, add_zero, sub_self, firstProbability_zero_gap,
    Real.norm_of_nonneg (by positivity)]

/-- At every finite time the leading probability is integrable over all
three-dimensional transfers by translation from the outgoing wave vector. -/
theorem integrable_probability_transfer (hμ : 0 < μ) (K : Space3) (g t : ℝ) :
    Integrable (probability μ K g t) :=
  (integrable_probability hμ zero_lt_one (kinetic μ ‖K‖) t
    (M := fun _ => g) measurable_const (fun _ => le_rfl)).comp_add_left K

end
end PhyslibColdAtoms.Scattering.RelativeStates
