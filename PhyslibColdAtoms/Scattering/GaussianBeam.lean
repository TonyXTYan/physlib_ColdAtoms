/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LegendreProjections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A Gaussian beam summed over all directions

## Overview

A Gaussian beam `e^{-s²|K - K₀|²}` with wave number `k = |K₀|` has the weight `e^{-(sk)²|e - n₀|²}` in the
direction `e`, on the sphere `|K| = k`. This file sums it over all directions.

## Key results

* `integral_exp_inner` : `a ∫ e^{a e·m} dΩ(e) = 4π sinh a`.
* `integral_exp_beam` : `∫ e^{-x²|e - m|²} dΩ(e) = π(1 - e^{-4x²})/x²`.

## Proof

Turning the frame changes no integral over the directions, so its slope at the start is zero. For `y e^{ax}` with
two components `x`, `y` of the direction this gives `∫ x e^{ax} = a ∫ y² e^{ax}`, and with `x² + y² + z² = 1` an
equation for `J(a) = ∫ e^{ax}`: `(aJ)'' = aJ`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Module
open scoped Topology

section Frame

variable (b : OrthonormalBasis (Fin 3) ℝ Space3)

/-- The slope of an average along a turn of the frame is zero. -/
private lemma integral_parts (a : ℝ) : ∫ n : Direction, coord b 1 n * Real.exp (a * coord b 1 n) ∂solidAngle =
    a * ∫ n : Direction, coord b 2 n ^ 2 * Real.exp (a * coord b 1 n) ∂solidAngle := by
  have c1 := continuous_coord b 1
  have c2 := continuous_coord b 2
  have h1 := hasDerivAt_turn_slope (g := fun _ => 1) (w := fun _ => 0) (p := Real.exp) (p' := Real.exp) a
    continuous_const continuous_const c1 c2 Real.continuous_exp Real.hasDerivAt_exp 0
  have h2 : (fun s : ℝ => ∫ n : Direction, (1 : ℝ) * ((-Real.sin s * coord b 1 n + Real.cos s * coord b 2 n) *
      Real.exp (0 + a * (Real.cos s * coord b 1 n + Real.sin s * coord b 2 n))) ∂solidAngle) =
      fun _ => ∫ n : Direction, coord b 2 n * Real.exp (a * coord b 1 n) ∂solidAngle := by
    funext s
    obtain ⟨b', -, h1, h2⟩ := exists_frame_turn b s
    rw [integral_frame b b' fun _ y z => z * Real.exp (a * y)]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    simp only [coord, h1, h2, inner_add_right, real_inner_smul_right, one_mul, zero_add]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, zero_add, one_mul, add_zero, sub_zero, neg_mul] at h3
  have i1 : Integrable (fun n : Direction => coord b 1 n * Real.exp (a * coord b 1 n)) solidAngle :=
    integrable_direction (by fun_prop)
  have i2 : Integrable (fun n : Direction => a * (coord b 2 n ^ 2 * Real.exp (a * coord b 1 n))) solidAngle :=
    integrable_direction (by fun_prop)
  have h4 : ∫ n : Direction, (a * (coord b 2 n ^ 2 * Real.exp (a * coord b 1 n)) -
      coord b 1 n * Real.exp (a * coord b 1 n)) ∂solidAngle = 0 := by
    rw [← h3]
    exact integral_congr_ae (ae_of_all _ fun n => by ring)
  rw [integral_sub i2 i1, integral_const_mul] at h4
  linarith

/-- The two other components have the same mean square. -/
private lemma integral_sq_eq (a : ℝ) : ∫ n : Direction, coord b 0 n ^ 2 * Real.exp (a * coord b 1 n) ∂solidAngle =
    ∫ n : Direction, coord b 2 n ^ 2 * Real.exp (a * coord b 1 n) ∂solidAngle := by
  rw [integral_frame b (b.reindex (Equiv.swap 0 2)) fun x y _ => x ^ 2 * Real.exp (a * y)]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  have e0 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
  have e1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
  simp only [coord, OrthonormalBasis.reindex_apply, e0, e1]

private lemma hasDerivAt_moment (j : ℕ) (a : ℝ) :
    HasDerivAt (fun a => ∫ n : Direction, coord b 1 n ^ j * Real.exp (a * coord b 1 n) ∂solidAngle)
      (∫ n : Direction, coord b 1 n ^ (j + 1) * Real.exp (a * coord b 1 n) ∂solidAngle) a := by
  have c1 := continuous_coord b 1
  refine hasDerivAt_integral_direction (F := fun a n => coord b 1 n ^ j * Real.exp (a * coord b 1 n))
    (F' := fun a n => coord b 1 n ^ (j + 1) * Real.exp (a * coord b 1 n)) (fun _ => by fun_prop) (by fun_prop)
    (fun s n => ?_) a
  refine ((((hasDerivAt_id s).mul_const (coord b 1 n)).exp).const_mul _).congr_deriv ?_
  simp only [id]; ring

private lemma integral_exp_coord (a : ℝ) :
    a * ∫ n : Direction, Real.exp (a * coord b 1 n) ∂solidAngle = 4 * Real.pi * Real.sinh a := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℝ → ℝ, ∀ j a, J j a = ∫ n : Direction, coord b 1 n ^ j * Real.exp (a * coord b 1 n) ∂solidAngle :=
    ⟨_, fun _ _ => rfl⟩
  have c0 := continuous_coord b 0
  have c1 := continuous_coord b 1
  have c2 := continuous_coord b 2
  have d : ∀ j a, HasDerivAt (J j) (J (j + 1) a) a := fun j a => by
    have := hasDerivAt_moment b j a
    rw [← hJ] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => hJ j x)
  have eq : ∀ a, 2 * J 1 a = a * (J 0 a - J 2 a) := fun a => by
    have h1 := integral_parts b a
    have h2 := integral_sq_eq b a
    have i : ∀ (g : Direction → ℝ), Continuous g → Integrable (fun n => g n ^ 2 * Real.exp (a * coord b 1 n)) solidAngle :=
      fun g hg => integrable_direction (by fun_prop)
    have h3 : J 0 a = (∫ n : Direction, coord b 0 n ^ 2 * Real.exp (a * coord b 1 n) ∂solidAngle) + J 2 a +
        ∫ n : Direction, coord b 2 n ^ 2 * Real.exp (a * coord b 1 n) ∂solidAngle := by
      have i01 : Integrable (fun n => coord b 0 n ^ 2 * Real.exp (a * coord b 1 n) +
          coord b 1 n ^ 2 * Real.exp (a * coord b 1 n)) solidAngle := (i _ c0).add (i _ c1)
      rw [hJ, hJ, ← integral_add (i _ c0) (i _ c1), ← integral_add i01 (i _ c2)]
      refine integral_congr_ae (ae_of_all _ fun n => ?_)
      have := sum_coord_sq b n
      simp only [pow_zero, one_mul]
      linear_combination (-Real.exp (a * coord b 1 n)) * this
    have h4 : J 1 a = ∫ n : Direction, coord b 1 n * Real.exp (a * coord b 1 n) ∂solidAngle := by rw [hJ]; simp
    rw [h2] at h3
    rw [h4, h1, h3]; ring
  have zero : J 0 0 = 4 * Real.pi := by rw [hJ, ← solidAngle_univ]; simp
  -- `(aJ)' ± aJ` solve equations of first order
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ a, J 0 a + a * J 1 a + ε * (a * J 0 a) = 4 * Real.pi * Real.exp (ε * a) := by
    intro ε hε a
    have d1 : ∀ a, HasDerivAt (fun a => (J 0 a + a * J 1 a + ε * (a * J 0 a)) * Real.exp (-(ε * a))) 0 a := fun a => by
      have h1 := ((d 0 a).add ((hasDerivAt_id a).mul (d 1 a))).add (((hasDerivAt_id a).mul (d 0 a)).const_mul ε)
      have h2 := (((hasDerivAt_id a).const_mul ε).neg).exp
      refine (h1.mul h2).congr_deriv ?_
      simp only [id, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, zero_add, one_mul, mul_one]
      linear_combination Real.exp (-(ε * a)) * eq a - Real.exp (-(ε * a)) * a * J 0 a * hε
    have h3 := is_const_of_deriv_eq_zero (fun a => (d1 a).differentiableAt) (fun a => (d1 a).deriv) a 0
    simp only [zero_mul, mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one, zero] at h3
    rw [← h3, mul_assoc, ← Real.exp_add]; simp
  have k1 := key 1 (by norm_num) a
  have k2 := key (-1) (by norm_num) a
  rw [Real.sinh_eq]
  have e : ∫ n : Direction, Real.exp (a * coord b 1 n) ∂solidAngle = J 0 a := by rw [hJ]; simp
  rw [e]
  rw [one_mul, one_mul] at k1
  rw [neg_one_mul, neg_one_mul] at k2
  linarith

end Frame

/-- **An exponential over all directions**: `a ∫ e^{a e·m} dΩ(e) = 4π sinh a`. -/
theorem integral_exp_inner (a : ℝ) (m : Direction) :
    a * ∫ e : Direction, Real.exp (a * inner ℝ (e : Space3) (m : Space3)) ∂solidAngle = 4 * Real.pi * Real.sinh a := by
  obtain ⟨b, -, -, hb, -⟩ := exists_frame_angle m m
  have e1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
  have h := integral_exp_coord (b.reindex (Equiv.swap 0 1)) a
  simpa only [coord, OrthonormalBasis.reindex_apply, e1, hb] using h

/-- **A Gaussian beam over all directions**: `∫ e^{-x²|e - m|²} dΩ(e) = π(1 - e^{-4x²})/x²`. -/
theorem integral_exp_beam {x : ℝ} (hx : x ≠ 0) (m : Direction) :
    ∫ e : Direction, Real.exp (-(x ^ 2 * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle =
      Real.pi * (1 - Real.exp (-(4 * x ^ 2))) / x ^ 2 := by
  have h := integral_exp_inner (2 * x ^ 2) m
  have e : ∀ e : Direction, Real.exp (-(x ^ 2 * ‖(e : Space3) - m‖ ^ 2)) =
      Real.exp (-(2 * x ^ 2)) * Real.exp (2 * x ^ 2 * inner ℝ (e : Space3) (m : Space3)) := fun e => by
    have h1 : ‖(e : Space3) - m‖ ^ 2 = 2 - 2 * inner ℝ (e : Space3) (m : Space3) := by
      rw [norm_sub_sq_real]; simp; ring
    rw [h1, ← Real.exp_add]; congr 1; ring
  simp only [e, integral_const_mul]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [eq_div_iff hx2]
  have e2 : Real.exp (-(2 * x ^ 2)) * Real.exp (2 * x ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp (-(2 * x ^ 2)) * Real.exp (-(2 * x ^ 2)) = Real.exp (-(4 * x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq] at h
  linear_combination Real.exp (-(2 * x ^ 2)) / 2 * h + Real.pi * e2 - Real.pi * e3

end PhyslibColdAtoms.Scattering
