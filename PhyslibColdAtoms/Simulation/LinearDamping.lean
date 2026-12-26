/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Damping and noise with a finite step

## Overview

One linear amplitude with damping and thermal noise obeys `dx = -x ds + √2 dW`, in units in which
its variance in equilibrium is `1`. A program replaces it by steps `x ↦ a x + b ξ`, `ξ` a fresh
random number of variance `1`. The noise is right and the damping is right, and still the
equilibrium of the steps is not that of the equation: it has the variance `b²/(1 - a²)`.

`s` is the length of the step in units of the damping time. Convergence to equilibrium requires
`|a| < 1`, hence `0 < s < 2` for Euler and Heun, and `s > 0` for implicit midpoint and the exact step.

| Step | `a` | `b²` | Variance in equilibrium |
|---|---|---|---|
| Euler | `1 - s` | `2s` | `1/(1 - s/2)`, too hot, first order |
| Heun, same noise in both stages | `1 - s + s²/2` | `2s(1 - s/2)²` | `1/(1 + s²/(4 - 2s))`, too cold, second order |
| Implicit midpoint | `(1 - s/2)/(1 + s/2)` | `2s/(1 + s/2)²` | `1` for every `s > 0` |
| Exact | `e^{-s}` | `1 - e^{-2s}` | `1` for every `s > 0` |

## Key results

* `variance_step`, `tendsto_variance` : the variance after a step, and its limit.
* `euler_variance`, `heun_variance`, `midpoint_variance`, `exact_variance` : the table.
* `heun_error` : the relative error of Heun's step lies between `s²/4` and `s²/3` for `s ≤ 1/2`
  (before division by one plus itself).
* `variance_convergence` : how fast the equilibrium is reached.

An amplitude in a gas is linear only for small departures; this is the bias of the step alone.
-/

namespace PhyslibColdAtoms.Simulation

open MeasureTheory ProbabilityTheory Filter Topology Real

/-- Variance after one step. -/
theorem variance_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ξ : Ω → ℝ} (hX : MemLp X 2 P) (hξ : MemLp ξ 2 P) (h : IndepFun X ξ P) (h1 : Var[ξ; P] = 1)
    (a b : ℝ) : Var[fun ω => a * X ω + b * ξ ω; P] = a ^ 2 * Var[X; P] + b ^ 2 := by
  have h2 : IndepFun (fun ω => a * X ω) (fun ω => b * ξ ω) P :=
    h.comp (measurable_const_mul a) (measurable_const_mul b)
  have := h2.variance_add (hX.const_mul a) (hξ.const_mul b)
  rw [Pi.add_def] at this
  rw [this, variance_const_mul, variance_const_mul, h1, mul_one]

/-- Variance after `n` steps, starting from `v`. -/
def varAfter (a b v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => a ^ 2 * varAfter a b v n + b ^ 2

variable {a b v s : ℝ}

/-- **The departure from equilibrium shrinks by `a²` in every step.** -/
theorem variance_convergence (h : a ^ 2 ≠ 1) (n : ℕ) :
    varAfter a b v n - b ^ 2 / (1 - a ^ 2) = (a ^ 2) ^ n * (v - b ^ 2 / (1 - a ^ 2)) := by
  have h' : 1 - a ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  induction n with
  | zero => simp [varAfter]
  | succ n ih =>
    rw [varAfter, pow_succ (a ^ 2) n]
    have h2 : a ^ 2 * varAfter a b v n + b ^ 2 - b ^ 2 / (1 - a ^ 2) =
        a ^ 2 * (varAfter a b v n - b ^ 2 / (1 - a ^ 2)) := by field_simp; ring
    rw [h2, ih]; ring

/-- **Equilibrium of the steps**: the variance `b²/(1 - a²)`, reached from every start. -/
theorem tendsto_variance (h : a ^ 2 < 1) :
    Tendsto (varAfter a b v) atTop (𝓝 (b ^ 2 / (1 - a ^ 2))) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) h).mul_const
    (v - b ^ 2 / (1 - a ^ 2))
  rw [zero_mul] at h1
  have h2 := h1.add_const (b ^ 2 / (1 - a ^ 2))
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [← variance_convergence h.ne, sub_add_cancel]

/-! ## The four steps -/

/-- Euler's step is too hot. -/
theorem euler_variance (hs : 0 < s) (h2 : s < 2) :
    (√(2 * s)) ^ 2 / (1 - (1 - s) ^ 2) = 1 / (1 - s / 2) := by
  rw [sq_sqrt (by positivity)]
  have h3 : 1 - s / 2 ≠ 0 := by linarith
  have h4 : 1 - (1 - s) ^ 2 = 2 * s * (1 - s / 2) := by ring
  rw [h4]; field_simp

/-- Heun's step with the same noise in both stages is too cold. -/
theorem heun_variance (hs : 0 < s) (h2 : s < 2) :
    (√(2 * s) * (1 - s / 2)) ^ 2 / (1 - (1 - s + s ^ 2 / 2) ^ 2) =
      1 / (1 + s ^ 2 / (4 - 2 * s)) := by
  rw [mul_pow, sq_sqrt (by positivity)]
  have h3 : 1 - s / 2 ≠ 0 := by linarith
  have h5 : 4 - 2 * s ≠ 0 := by linarith
  have h6 : 1 - s / 2 + s ^ 2 / 4 ≠ 0 := by nlinarith [sq_nonneg (s - 1)]
  have h7 : 1 + s ^ 2 / (4 - 2 * s) ≠ 0 := by
    have : 0 < 4 - 2 * s := by linarith
    positivity
  have h4 : 1 - (1 - s + s ^ 2 / 2) ^ 2 = 2 * s * (1 - s / 2) * (1 - s / 2 + s ^ 2 / 4) := by ring
  rw [h4, div_eq_div_iff (by positivity) h7]
  field_simp
  ring

/-- The implicit midpoint step has the right equilibrium for every step length. -/
theorem midpoint_variance (hs : 0 < s) :
    (√(2 * s) / (1 + s / 2)) ^ 2 / (1 - ((1 - s / 2) / (1 + s / 2)) ^ 2) = 1 := by
  rw [div_pow, sq_sqrt (by positivity)]
  have h1 : 1 + s / 2 ≠ 0 := by positivity
  have h2 : 1 - ((1 - s / 2) / (1 + s / 2)) ^ 2 = 2 * s / (1 + s / 2) ^ 2 := by field_simp; ring
  rw [h2, div_self (by positivity)]

/-- So does the exact step. -/
theorem exact_variance (hs : 0 < s) :
    (√(1 - exp (-(2 * s)))) ^ 2 / (1 - exp (-s) ^ 2) = 1 := by
  have h : exp (-(2 * s)) < 1 := exp_lt_one_iff.2 (by linarith)
  have h1 : exp (-s) ^ 2 = exp (-(2 * s)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [sq_sqrt (by linarith), h1, div_self (by linarith)]

/-- The midpoint step damps, however long it is. -/
theorem midpoint_sq_lt_one (hs : 0 < s) : ((1 - s / 2) / (1 + s / 2)) ^ 2 < 1 := by
  rw [div_pow, div_lt_one (by positivity)]
  nlinarith

/-- Heun's step damps for `s < 2`, and only there. -/
theorem heun_sq_lt_one_iff (hs : 0 < s) : (1 - s + s ^ 2 / 2) ^ 2 < 1 ↔ s < 2 := by
  have h : 0 < 1 - s + s ^ 2 / 2 := by nlinarith [sq_nonneg (s - 1)]
  rw [sq_lt_one_iff₀ h.le]
  constructor <;> intro h2 <;> nlinarith

/-- **Size of the error of Heun's step**: second order, `s²/4` to `s²/3` for `s ≤ 1/2`. The
variance is `1/(1 + e)` with this `e`. -/
theorem heun_error (hs : 0 < s) (h2 : s ≤ 1 / 2) :
    s ^ 2 / 4 ≤ s ^ 2 / (4 - 2 * s) ∧ s ^ 2 / (4 - 2 * s) ≤ s ^ 2 / 3 :=
  ⟨div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith),
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)⟩

/-- **Step for a wanted accuracy.** A relative error of at most `ε` in the variance needs
`s ≤ √(4ε)` with Heun's step, up to the higher order: `s²/4 ≤ e` for the `e` of `heun_error`. The
midpoint and the exact step have no such limit. -/
theorem heun_step_le {ε : ℝ} (hs : 0 < s) (h2 : s < 2) (h : s ^ 2 / (4 - 2 * s) ≤ ε) :
    s ≤ √(4 * ε) := by
  apply le_sqrt_of_sq_le
  have h3 : s ^ 2 / 4 ≤ s ^ 2 / (4 - 2 * s) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  linarith

end PhyslibColdAtoms.Simulation
