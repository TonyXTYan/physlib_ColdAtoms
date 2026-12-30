/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.VortexDipole
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rotation of two vortices of equal circulation

## Overview

Two equal point vortices a distance d apart travel round their midpoint. Each has
speed |Γ|/(2πd) and radius d/2, so their signed angular velocity is Γ/(πd²).
The point vortex velocity law is assumed on the open plane. There are no walls,
background flow, sound or dissipation.

## Key results

* `IsPair.midpoint` and `IsPair.distance` give the two invariants for every solution.
* `rotating_pair` constructs the orbit for any centre and nonzero initial offset.
  Positive circulation gives anticlockwise motion. Reversing the sign reverses the orbit.

## Reference

H. Aref, *Point vortex dynamics — a classical mathematics playground*, J. Math. Phys. 48,
065401 (2007).
-/

namespace PhyslibColdAtoms.PointVortex

open ComplexConjugate

/-- Two distinct vortices, each carried by the other with the same signed circulation. -/
structure IsPair (Γ : ℝ) (x y : ℝ → ℂ) : Prop where
  apart : ∀ t, x t ≠ y t
  first : ∀ t, HasDerivAt x (velocity Γ (x t - y t)) t
  second : ∀ t, HasDerivAt y (velocity Γ (y t - x t)) t

private theorem reverse_velocity (Γ : ℝ) (r : ℂ) :
    velocity Γ (-r) = -velocity Γ r := by
  rw [velocity, velocity, map_neg, div_neg, smul_neg]

variable {Γ : ℝ} {x y : ℝ → ℂ}

/-- The midpoint stays fixed. -/
theorem IsPair.midpoint (h : IsPair Γ x y) (t : ℝ) :
    (x t + y t) / 2 = (x 0 + y 0) / 2 := by
  have hd (s : ℝ) : HasDerivAt (fun u => x u + y u) 0 s := by
    have hh := (h.first s).fun_add (h.second s)
    rw [← neg_sub (x s) (y s), reverse_velocity, add_neg_cancel] at hh
    exact hh
  exact congrArg (fun z : ℂ => z / 2)
    (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0)

/-- The separation can turn, but its length stays fixed. -/
theorem IsPair.distance (h : IsPair Γ x y) (t : ℝ) :
    ‖x t - y t‖ = ‖x 0 - y 0‖ := by
  have hd (s : ℝ) : HasDerivAt (fun u => ‖x u - y u‖ ^ 2) 0 s := by
    have hh := ((h.first s).fun_sub (h.second s)).norm_sq
    rw [← neg_sub (x s) (y s), reverse_velocity, sub_neg_eq_add, inner_add_right,
      inner_velocity Γ (sub_ne_zero.mpr (h.apart s)), add_zero, mul_zero] at hh
    exact hh
  have he : ‖x t - y t‖ ^ 2 = ‖x 0 - y 0‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- Angular velocity in radians per unit time for full separation d > 0. -/
noncomputable def angularVelocity (Γ d : ℝ) : ℝ := Γ / (Real.pi * d ^ 2)

/-- Rotated displacement from the centre. The other vortex has the opposite displacement. -/
noncomputable def orbit (Γ : ℝ) (u : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (↑(t * angularVelocity Γ (2 * ‖u‖)) * Complex.I) * u

@[simp] theorem orbit_zero (Γ : ℝ) (u : ℂ) : orbit Γ u 0 = u := by simp [orbit]

/-- The radius of the explicit orbit is constant. -/
theorem norm_orbit (Γ : ℝ) (u : ℂ) (t : ℝ) : ‖orbit Γ u t‖ = ‖u‖ := by
  rw [orbit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem velocity_double (Γ : ℝ) {u : ℂ} (hu : u ≠ 0) :
    velocity Γ (2 * u) = (angularVelocity Γ (2 * ‖u‖) : ℂ) * Complex.I * u := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : conj u ≠ 0 := (map_ne_zero _).mpr hu
  have hn : (‖u‖ : ℂ) ^ 2 = u * conj u := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [velocity, Complex.real_smul, angularVelocity, map_mul, map_ofNat]
  push_cast
  rw [mul_pow, hn]
  field_simp

/-- For every initial midpoint c and nonzero offset u, the two rotating points solve
the equal-circulation equations at every real time. -/
theorem rotating_pair (Γ : ℝ) (c : ℂ) {u : ℂ} (hu : u ≠ 0) :
    IsPair Γ (fun t => c + orbit Γ u t) (fun t => c - orbit Γ u t) := by
  have hn (t : ℝ) : orbit Γ u t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_orbit]
    exact norm_ne_zero_iff.mpr hu
  have hd (t : ℝ) : HasDerivAt (orbit Γ u) (velocity Γ (2 * orbit Γ u t)) t := by
    rw [velocity_double Γ (hn t), norm_orbit]
    let w := angularVelocity Γ (2 * ‖u‖)
    have hw : HasDerivAt (fun s : ℝ => s * w) w t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const w
    have he := (hw.ofReal_comp.mul_const Complex.I).cexp.mul_const u
    rw [mul_comm (Complex.exp (↑(t * w) * Complex.I)) ((w : ℂ) * Complex.I),
      mul_assoc ((w : ℂ) * Complex.I)] at he
    exact he
  constructor
  · intro t
    apply sub_ne_zero.mp
    change c + orbit Γ u t - (c - orbit Γ u t) ≠ 0
    rw [show c + orbit Γ u t - (c - orbit Γ u t) = 2 * orbit Γ u t by ring]
    exact mul_ne_zero two_ne_zero (hn t)
  · intro t
    rw [show c + orbit Γ u t - (c - orbit Γ u t) = 2 * orbit Γ u t by ring]
    exact (hd t).const_add c
  · intro t
    rw [show c - orbit Γ u t - (c + orbit Γ u t) = -(2 * orbit Γ u t) by ring,
      reverse_velocity]
    exact (hd t).const_sub c

end PhyslibColdAtoms.PointVortex
