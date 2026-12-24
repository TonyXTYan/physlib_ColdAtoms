/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Legendre polynomials

## Overview

The partial wave with angular momentum `l` of a beam along an axis depends on the direction through
the Legendre polynomial `P_l(cos ϑ)`. Mathlib has the shifted ones but not their bound, so they are
built here from `P_0 = 1` by the raising step `P_{l+1} = x P_l - (1 - x²) P_l'/(l + 1)`.

## Key results

* `legendre_ode` : `(1 - x²)P'' - 2x P' + l(l+1) P = 0`, the angular equation.
* `legendre_add_two` : the usual recurrence `(l+2) P_{l+2} = (2l+3) x P_{l+1} - (l+1) P_l`, which
  with `P_0 = 1`, `P_1 = x` shows that these are the usual polynomials.
* `legendre_neg` : `P_l(-x) = (-1)^l P_l(x)`; `legendre_one_eq` : `P_l(1) = 1`.
* `abs_legendre_le_one` : `|P_l(x)| ≤ 1` for `|x| ≤ 1`.
-/

namespace PhyslibColdAtoms.Scattering

open Polynomial Set

/-- The Legendre polynomials, by the raising step. -/
noncomputable def legendreP : ℕ → ℝ[X]
  | 0 => 1
  | l + 1 => X * legendreP l - C ((l + 1 : ℝ)⁻¹) * ((1 - X ^ 2) * derivative (legendreP l))

/-- `P_l(x)`. -/
noncomputable def legendre (l : ℕ) (x : ℝ) : ℝ := (legendreP l).eval x

private lemma inv_mul_C (l : ℕ) : (C ((l + 1 : ℝ)⁻¹) : ℝ[X]) * ((l : ℝ[X]) + 1) = 1 := by
  have : ((l : ℝ[X]) + 1) = C ((l : ℝ) + 1) := by simp
  rw [this, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]

lemma legendreP_ode_and (l : ℕ) :
    (1 - X ^ 2) * derivative (derivative (legendreP l)) - 2 * X * derivative (legendreP l) +
        (l : ℝ[X]) * ((l : ℝ[X]) + 1) * legendreP l = 0 ∧
      derivative (legendreP (l + 1)) = X * derivative (legendreP l) + ((l : ℝ[X]) + 1) * legendreP l := by
  -- the slope of the next one, from the equation
  have step : ∀ l : ℕ, (1 - X ^ 2) * derivative (derivative (legendreP l)) -
      2 * X * derivative (legendreP l) + (l : ℝ[X]) * ((l : ℝ[X]) + 1) * legendreP l = 0 →
      derivative (legendreP (l + 1)) = X * derivative (legendreP l) + ((l : ℝ[X]) + 1) * legendreP l := by
    intro l h
    have hi := inv_mul_C l
    set c : ℝ[X] := C ((l + 1 : ℝ)⁻¹) with hc
    have dc : derivative c = 0 := derivative_C
    rw [legendreP, ← hc]
    simp only [derivative_sub, derivative_mul, derivative_X, dc, derivative_one, derivative_X_pow]
    simp only [Nat.cast_ofNat, map_ofNat, zero_mul, zero_add, one_mul, zero_sub]
    linear_combination (-c) * h + ((l : ℝ[X]) * legendreP l) * hi
  induction l with
  | zero =>
    have h : (1 - X ^ 2) * derivative (derivative (legendreP 0)) -
        2 * X * derivative (legendreP 0) + ((0 : ℕ) : ℝ[X]) * (((0 : ℕ) : ℝ[X]) + 1) * legendreP 0 = 0 := by
      simp [legendreP]
    exact ⟨h, step 0 h⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih
    have hi := inv_mul_C l
    have h3 : derivative (derivative (legendreP (l + 1))) =
        X * derivative (derivative (legendreP l)) + ((l : ℝ[X]) + 2) * derivative (legendreP l) := by
      rw [h2]
      simp only [derivative_add, derivative_mul, derivative_X, derivative_natCast, derivative_one]
      ring
    have h : (1 - X ^ 2) * derivative (derivative (legendreP (l + 1))) -
        2 * X * derivative (legendreP (l + 1)) +
        ((l + 1 : ℕ) : ℝ[X]) * (((l + 1 : ℕ) : ℝ[X]) + 1) * legendreP (l + 1) = 0 := by
      rw [h3, h2, legendreP]
      push_cast
      linear_combination X * h1 - (((l : ℝ[X]) + 2) * ((1 - X ^ 2) * derivative (legendreP l))) * hi
    exact ⟨h, step (l + 1) h⟩

/-- The slope of `P_l`. -/
noncomputable def legendre' (l : ℕ) (x : ℝ) : ℝ := (derivative (legendreP l)).eval x

/-- The second derivative of `P_l`. -/
noncomputable def legendre'' (l : ℕ) (x : ℝ) : ℝ := (derivative (derivative (legendreP l))).eval x

lemma hasDerivAt_legendre (l : ℕ) (x : ℝ) : HasDerivAt (legendre l) (legendre' l x) x :=
  (legendreP l).hasDerivAt x

lemma hasDerivAt_legendre' (l : ℕ) (x : ℝ) : HasDerivAt (legendre' l) (legendre'' l x) x :=
  (derivative (legendreP l)).hasDerivAt x

lemma continuous_legendre (l : ℕ) : Continuous (legendre l) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_legendre l x).continuousAt

@[simp] lemma legendre_zero (x : ℝ) : legendre 0 x = 1 := by simp [legendre, legendreP]

/-- The raising step. -/
lemma legendre_succ (l : ℕ) (x : ℝ) :
    legendre (l + 1) x = x * legendre l x - (1 - x ^ 2) * legendre' l x / (l + 1) := by
  simp only [legendre, legendre', legendreP, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_pow]
  ring

@[simp] lemma legendre_one (x : ℝ) : legendre 1 x = x := by
  rw [legendre_succ]; simp [legendre', legendreP]

/-- **Legendre's equation**, the angular equation of a wave with angular momentum `l`. -/
theorem legendre_ode (l : ℕ) (x : ℝ) :
    (1 - x ^ 2) * legendre'' l x - 2 * x * legendre' l x + l * (l + 1) * legendre l x = 0 := by
  have h := congrArg (Polynomial.eval x) (legendreP_ode_and l).1
  simpa [legendre, legendre', legendre''] using h

lemma legendre'_succ (l : ℕ) (x : ℝ) :
    legendre' (l + 1) x = x * legendre' l x + (l + 1) * legendre l x := by
  have h := congrArg (Polynomial.eval x) (legendreP_ode_and l).2
  simpa [legendre, legendre'] using h

/-- **The usual recurrence** `(l+2) P_{l+2} = (2l+3) x P_{l+1} - (l+1) P_l`. -/
theorem legendre_add_two (l : ℕ) (x : ℝ) :
    (l + 2) * legendre (l + 2) x = (2 * l + 3) * x * legendre (l + 1) x - (l + 1) * legendre l x := by
  have h1 := legendre_succ (l + 1) x
  have h2 := legendre_succ l x
  have h3 := legendre'_succ l x
  push_cast at h1
  rw [show l + 1 + 1 = l + 2 by rfl, show ((l : ℝ) + 1 + 1) = l + 2 by ring] at h1
  have e1 : (l + 2) * legendre (l + 2) x =
      (l + 2) * (x * legendre (l + 1) x) - (1 - x ^ 2) * legendre' (l + 1) x := by
    rw [h1]; field_simp
  have e2 : (1 - x ^ 2) * legendre' l x = (l + 1) * (x * legendre l x - legendre (l + 1) x) := by
    rw [h2]; field_simp; ring
  rw [e1, h3]
  linear_combination (-x) * e2

/-- **Parity**: `P_l(-x) = (-1)^l P_l(x)`. -/
theorem legendre_neg (l : ℕ) (x : ℝ) : legendre l (-x) = (-1) ^ l * legendre l x := by
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more l h1 h2 =>
    have e1 := legendre_add_two l (-x)
    have e2 := legendre_add_two l x
    have h0 : ((l : ℝ) + 2) ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 ?_
    rw [e1, h1, h2]
    linear_combination (-(-1) ^ l) * e2

/-- `P_l(1) = 1`. -/
@[simp] lemma legendre_at_one (l : ℕ) : legendre l 1 = 1 := by
  induction l with
  | zero => simp
  | succ l ih => rw [legendre_succ, ih]; simp

/-- **`|P_l(x)| ≤ 1`** on `[-1, 1]`: the sum `P² + (1 - x²)P'²/(l(l+1))` grows from `x = 0` to
`x = 1`, where it is `1`. -/
theorem abs_legendre_le_one (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |legendre l x| ≤ 1 := by
  -- it is enough to look at `x ≥ 0`
  have key : ∀ x ∈ Icc (0 : ℝ) 1, |legendre l x| ≤ 1 := by
    intro x hx
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp
    have hl : (0 : ℝ) < l * (l + 1) := by
      have : (0 : ℝ) < l := by exact_mod_cast h0
      positivity
    set F : ℝ → ℝ := fun x => legendre l x ^ 2 + (1 - x ^ 2) * legendre' l x ^ 2 / (l * (l + 1))
      with hF
    have dF : ∀ y, HasDerivAt F (2 * y * legendre' l y ^ 2 / (l * (l + 1))) y := fun y => by
      have h1 := (hasDerivAt_legendre l y).pow 2
      have h2 := ((hasDerivAt_pow 2 y).const_sub 1).mul ((hasDerivAt_legendre' l y).pow 2)
      refine (h1.add (h2.div_const (l * (l + 1)))).congr_deriv ?_
      have h3 := legendre_ode l y
      simp only [Pi.pow_apply]
      field_simp
      push_cast
      linear_combination (2 * legendre' l y) * h3
    have hm : MonotoneOn F (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun y _ => (dF y).continuousAt.continuousWithinAt)
        (fun y _ => (dF y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(dF y).deriv]
      have := hy.1
      positivity
    have h1 := hm hx (right_mem_Icc.2 zero_le_one) hx.2
    have h2 : F 1 = 1 := by simp [hF]
    have h3 : 0 ≤ (1 - x ^ 2) * legendre' l x ^ 2 / (l * (l + 1)) := by
      have : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
    rw [h2] at h1
    exact (sq_le_one_iff_abs_le_one _).1 (by simp only [hF] at h1; linarith)
  rcases abs_le.1 hx with ⟨h1, h2⟩
  rcases le_total 0 x with h | h
  · exact key x ⟨h, h2⟩
  · have := key (-x) ⟨by linarith, by linarith⟩
    rwa [legendre_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this

end PhyslibColdAtoms.Scattering
