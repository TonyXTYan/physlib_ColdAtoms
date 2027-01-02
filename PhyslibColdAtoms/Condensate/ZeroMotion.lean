/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Motion of a simple zero in the plane

## Overview

Represent a complex field by the pair of its real and imaginary parts. Along a
differentiable path of zeros the total derivative vanishes. The spatial
derivative `J` therefore sends the velocity to minus the partial time derivative.
When its two columns are independent this fixes the velocity.

Compare two such paths at an instant. Suppose the spatial derivatives agree
and the partial time derivatives differ by `-b R J eₓ`, where `R`
turns a vector anticlockwise through a right angle. Then the velocity difference
is linear in `b`. This is a local statement. The differentiable paths and the
change of time derivative are hypotheses.

## Key results

* `Motion.velocity` and `velocity_unique` give the equation and uniqueness.
* `Motion.response_eq` gives both components of the velocity change.
* `tilted_positive` and `tilted_negative` realise both orientations with moving
  zeros. `singular_example` exhibits two velocities at a degenerate zero.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

open Filter Topology

/-- Coordinates in a right-handed plane, also used for real and imaginary parts. -/
abbrev Plane := ℝ × ℝ

/-- The spatial derivative obtained by holding the time fixed. -/
def spatial (A : (ℝ × Plane) →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  A.comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- Signed area of the two columns in the order x, y. -/
def jacobian (J : Plane →L[ℝ] Plane) : ℝ :=
  (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1

/-- A positive quarter turn, multiplication by the imaginary unit. -/
def turn (p : Plane) : Plane := (-p.2, p.1)

/-- The field has derivative `A` at the event. Its zero follows the given
path locally, with instantaneous velocity `v`. -/
structure Motion (F : ℝ × Plane → Plane) (r : ℝ → Plane) (t : ℝ)
    (A : (ℝ × Plane) →L[ℝ] Plane) (v : Plane) : Prop where
  field : HasFDerivAt F A (t, r t)
  path : HasDerivAt r v t
  zero : ∀ᶠ u in 𝓝 t, F (u, r u) = 0

variable {F G : ℝ × Plane → Plane} {r q : ℝ → Plane} {t b : ℝ}
  {A B : (ℝ × Plane) →L[ℝ] Plane} {v w : Plane} {J : Plane →L[ℝ] Plane}

/-- The chain rule fixes the image of the velocity even in the singular case. -/
theorem Motion.velocity (m : Motion F r t A v) : spatial A v = -A (1, 0) := by
  have h := m.field.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk m.path)
  have e := h.unique ((hasDerivAt_const t (0 : Plane)).congr_of_eventuallyEq m.zero)
  apply eq_neg_of_add_eq_zero_left
  change A (0, v) + A (1, 0) = 0
  rw [← map_add]
  simpa using e

private theorem columns (J : Plane →L[ℝ] Plane) (v : Plane) :
    J v = v.1 • J (1, 0) + v.2 • J (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp [Prod.smul_mk, Prod.mk_add_mk]

/-- At a simple zero, equal images imply equal velocities. -/
theorem velocity_unique (h : jacobian J ≠ 0) (e : J v = J w) : v = w := by
  rw [columns J v, columns J w] at e
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  apply Prod.ext <;> apply mul_left_cancel₀ h <;> unfold jacobian
  · linear_combination (J (0, 1)).2 * h₁ - (J (0, 1)).1 * h₂
  · linear_combination (J (1, 0)).1 * h₂ - (J (1, 0)).2 * h₁

/-- Velocity change due to `-b R J eₓ` in the time derivative. Use this
formula only for nonzero Jacobian determinant. -/
def response (J : Plane →L[ℝ] Plane) (b : ℝ) : Plane :=
  (-(b * ((J (1, 0)).1 * (J (0, 1)).1 + (J (1, 0)).2 * (J (0, 1)).2)) / jacobian J,
    b * ((J (1, 0)).1 ^ 2 + (J (1, 0)).2 ^ 2) / jacobian J)

/-- The response scales with the signed perturbation. -/
theorem response_smul (J : Plane →L[ℝ] Plane) (a b : ℝ) :
    response J (a * b) = a • response J b := by
  ext <;> simp [response] <;> ring

/-- Superposition of perturbations in the same direction. -/
theorem response_add (J : Plane →L[ℝ] Plane) (a b : ℝ) :
    response J (a + b) = response J a + response J b := by
  ext <;> simp [response] <;> ring

/-- The two components solve the linear equation for a simple zero. -/
theorem response_solves (h : jacobian J ≠ 0) (b : ℝ) :
    J (response J b) = b • turn (J (1, 0)) := by
  rw [columns]
  apply Prod.ext <;> simp [turn, response] <;> field_simp <;> unfold jacobian <;> ring

/-- Subtracting the two chain rules needs only a common spatial derivative. -/
theorem Motion.difference (m : Motion F r t A v) (n : Motion G q t B w)
    (hs : spatial B = spatial A) :
    spatial A (w - v) = -(B (1, 0) - A (1, 0)) := by
  rw [map_sub, m.velocity, ← hs, n.velocity]
  abel

/-- The change of velocity is second minus first. Only the specified
first derivatives and a simple zero are needed, irrespective of the field law. -/
theorem Motion.response_eq (m : Motion F r t A v) (n : Motion G q t B w)
    (hs : spatial B = spatial A) (h : jacobian (spatial A) ≠ 0)
    (ht : B (1, 0) - A (1, 0) = -(b • turn (spatial A (1, 0)))) :
    w - v = response (spatial A) b := by
  apply velocity_unique h
  rw [m.difference n hs, ht, neg_neg, response_solves h]

/-- A straight path of zeros of a linear field through the origin. -/
theorem linear_motion (h : A (1, v) = 0) :
    Motion A (fun u => u • v) 0 A v := by
  refine ⟨A.hasFDerivAt, ?_, ?_⟩
  · simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  · filter_upwards with u
    rw [show (u, u • v) = u • ((1, v) : ℝ × Plane) by simp [Prod.smul_mk],
      map_smul, h, smul_zero]

/-- The family `(2x + y, s y - 2bt)`. Changing the sign of `s` reverses
orientation. The shear gives a nonzero change along x as well as along y. -/
def tilted (s b : ℝ) : (ℝ × Plane) →L[ℝ] Plane :=
  let t := ContinuousLinearMap.fst ℝ ℝ Plane
  let p := ContinuousLinearMap.snd ℝ ℝ Plane
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  ((2 : ℝ) • x + y).prod (s • y - (2 * b) • t)

/-- Positive orientation, with velocity `(-b, 2b)`. -/
theorem tilted_positive (b : ℝ) :
    jacobian (spatial (tilted 1 b)) = 2 ∧
    Motion (tilted 1 b) (fun u => u • (-b, 2 * b)) 0 (tilted 1 b) (-b, 2 * b) ∧
    response (spatial (tilted 1 0)) b = (-b, 2 * b) := by
  refine ⟨?_, linear_motion ?_, ?_⟩ <;>
    norm_num [response, jacobian, spatial, tilted, Prod.ext_iff]
  constructor <;> ring

/-- Negative orientation, with velocity `(b, -2b)`. -/
theorem tilted_negative (b : ℝ) :
    jacobian (spatial (tilted (-1) b)) = -2 ∧
    Motion (tilted (-1) b) (fun u => u • (b, -(2 * b))) 0 (tilted (-1) b) (b, -(2 * b)) ∧
    response (spatial (tilted (-1) 0)) b = (b, -(2 * b)) := by
  refine ⟨?_, linear_motion ?_, ?_⟩ <;>
    norm_num [response, jacobian, spatial, tilted, Prod.ext_iff]
  ring

/-- A field with only one independent component admits two different
velocities through the same zero. -/
theorem singular_example :
    jacobian (spatial (tilted 0 0)) = 0 ∧
    Motion (tilted 0 0) (fun u => u • (0 : Plane)) 0 (tilted 0 0) 0 ∧
    Motion (tilted 0 0) (fun u => u • ((1, -2) : Plane)) 0 (tilted 0 0) (1, -2) := by
  refine ⟨?_, linear_motion ?_, linear_motion ?_⟩ <;>
    norm_num [jacobian, spatial, tilted, Prod.ext_iff]

end PhyslibColdAtoms.ZeroMotion
