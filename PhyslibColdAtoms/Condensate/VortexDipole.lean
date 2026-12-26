/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Translation of a point vortex dipole

Two point vortices of circulation `Γ` and `-Γ` in the unbounded plane travel together. Their
separation vector stays fixed. At distance `d > 0` their speed is `|Γ|/(2πd)` and their motion
is perpendicular to the line joining them.

We identify the plane with `ℂ`. Multiplication by `I` turns a vector anticlockwise through a
right angle, and `1 / conj r = r / ‖r‖²` away from the origin. In the point vortex model each
vortex moves with the velocity induced by the other. Reversing the circulation and the
displacement together leaves this velocity unchanged.

We assume this velocity law with no background flow, boundaries or dissipation. Deriving it
from the Gross–Pitaevskii equation for a condensate with finite cores lies outside this result.

## Reference

H. Aref, *Point vortex dynamics — a classical mathematics playground*, J. Math. Phys. 48,
065401 (2007).
-/

namespace PhyslibColdAtoms.PointVortex

open ComplexConjugate

/-- Velocity at displacement `r` from a point vortex of signed circulation `Γ`.
The physical law applies only away from the core. Lean takes division by zero to be zero. -/
noncomputable def velocity (Γ : ℝ) (r : ℂ) : ℂ :=
  (Γ / (2 * Real.pi)) • (Complex.I / conj r)

/-- The induced velocity is perpendicular to the displacement. -/
theorem inner_velocity (Γ : ℝ) {r : ℂ} (hr : r ≠ 0) : inner ℝ r (velocity Γ r) = 0 := by
  rw [velocity, inner_smul_right, Complex.inner, div_mul_cancel₀ _ ((map_ne_zero _).mpr hr),
    Complex.I_re, mul_zero]

/-- The speed varies inversely with the distance to the vortex. -/
theorem norm_velocity (Γ : ℝ) (r : ℂ) :
    ‖velocity Γ r‖ = |Γ| / (2 * Real.pi * ‖r‖) := by
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos two_pos Real.pi_pos), norm_div, Complex.norm_I, Complex.norm_conj,
    ← mul_div_assoc, mul_one, ← div_mul_eq_div_div]

/-- The two vortices of a dipole induce equal velocities at each other's positions. -/
theorem velocity_swap (Γ : ℝ) (x y : ℂ) :
    velocity (-Γ) (x - y) = velocity Γ (y - x) := by
  rw [← neg_sub y x, velocity, velocity, neg_div, map_neg, div_neg, neg_smul, smul_neg, neg_neg]

/-- Two distinct trajectories in the plane with circulations `Γ` at `x` and `-Γ` at `y`,
each advected by the other vortex alone. -/
structure IsDipole (Γ : ℝ) (x y : ℝ → ℂ) : Prop where
  /-- The cores never coincide. -/
  apart : ∀ t, x t ≠ y t
  /-- The second vortex carries the first. -/
  first : ∀ t, HasDerivAt x (velocity (-Γ) (x t - y t)) t
  /-- The first vortex carries the second. -/
  second : ∀ t, HasDerivAt y (velocity Γ (y t - x t)) t

/-- Every distinct pair of starting points admits a translating solution for all real times. -/
theorem translating_dipole (Γ : ℝ) {a b : ℂ} (hab : a ≠ b) :
    IsDipole Γ (fun t => a + t • velocity Γ (b - a)) (fun t => b + t • velocity Γ (b - a)) where
  apart _ h := hab (add_right_cancel h)
  first t := by
    rw [velocity_swap, add_sub_add_right_eq_sub]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (velocity Γ (b - a))).const_add a
  second t := by
    rw [add_sub_add_right_eq_sub]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (velocity Γ (b - a))).const_add b

variable {Γ : ℝ} {x y : ℝ → ℂ}

/-- The whole separation vector of a dipole is constant, including its direction. -/
theorem IsDipole.separation (h : IsDipole Γ x y) (t : ℝ) : y t - x t = y 0 - x 0 := by
  have hd (s : ℝ) : HasDerivAt (fun u => y u - x u) 0 s := by
    simpa only [velocity_swap, sub_self] using (h.second s).fun_sub (h.first s)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

private theorem eq_of_constant_velocity {u : ℂ} (h : ∀ t, HasDerivAt x u t) (t : ℝ) :
    x t = x 0 + t • u := by
  have hd (s : ℝ) : HasDerivAt (fun v => x v - v • u) 0 s := by
    simpa only [one_smul, sub_self] using (h s).fun_sub ((hasDerivAt_id' s).smul_const u)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  apply sub_eq_iff_eq_add.mp
  simpa only [zero_smul, sub_zero] using hc

/-- Every dipole solving the equations follows the translating solution fixed by its initial
positions. -/
theorem IsDipole.translation (h : IsDipole Γ x y) (t : ℝ) :
    x t = x 0 + t • velocity Γ (y 0 - x 0) ∧ y t = y 0 + t • velocity Γ (y 0 - x 0) := by
  constructor
  · apply eq_of_constant_velocity _ t
    intro s
    simpa only [velocity_swap, h.separation] using h.first s
  · apply eq_of_constant_velocity _ t
    intro s
    simpa only [h.separation] using h.second s

end PhyslibColdAtoms.PointVortex
