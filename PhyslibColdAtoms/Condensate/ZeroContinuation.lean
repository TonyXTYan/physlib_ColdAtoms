/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroMotion
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local continuation of a simple zero

## Overview

At a zero of a field jointly continuously differentiable in time and the two
space coordinates, assume that the spatial derivative has nonzero determinant.
The implicit function theorem then gives a continuously differentiable path
of zeros and its velocity. In a neighbourhood of the event in space and time,
every zero lies on this path.

The path is defined as a function on the real line for convenience. Only its
values near the given time are determined. The theorem supplies no sampling
interval and makes no assertion about continuation through a singular zero.

## Key results

* `motion_with_inverse` gives the velocity by applying the inverse spatial
  derivative to minus the partial time derivative.
* `exists_motion` and `exists_motion_fderiv` construct a path satisfying
  the chain rule in `Motion.velocity`.
* `path_unique` compares the path with any continuous path of zeros through
  the event. `tilted_continuation` checks the construction for a sheared core.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

open Filter Topology

variable {F : ℝ × Plane → Plane} {t : ℝ} {x : Plane} {A : (ℝ × Plane) →L[ℝ] Plane}

/-- A nonzero two-dimensional Jacobian determinant suffices for invertibility
as a continuous linear map. -/
theorem invertible_of_jacobian {J : Plane →L[ℝ] Plane} (h : jacobian J ≠ 0) :
    J.IsInvertible := by
  have hi : Function.Injective J.toLinearMap := fun _ _ e => velocity_unique h e
  have hb : Function.Bijective J.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- A simple zero of a jointly C¹ field lies on a local C¹ path. The last
equivalence describes all zeros in a spacetime neighbourhood of `(t, x)`.
The motion has the velocity obtained by solving the differentiated equation. -/
theorem motion_with_inverse (hf : ContDiffAt ℝ 1 F (t, x)) (h0 : F (t, x) = 0)
    (hd : HasFDerivAt F A (t, x)) (h : jacobian (spatial A) ≠ 0) :
    ∃ r : ℝ → Plane, r t = x ∧ Motion F r t A (-((spatial A).inverse (A (1, 0)))) ∧
      ContDiffAt ℝ 1 r t ∧ (∀ᶠ z in 𝓝 (t, x), F z = 0 ↔ r z.1 = z.2) := by
  obtain rfl := hd.fderiv
  have hi := invertible_of_jacobian h
  let r := hf.implicitFunction one_ne_zero hi
  have hr : r t = x := hf.implicitFunction_apply_self one_ne_zero hi
  refine ⟨r, hr, ⟨?_, ?_, ?_⟩, hf.contDiffAt_implicitFunction one_ne_zero hi, ?_⟩
  · rw [hr]
    exact hd
  · exact (hf.hasStrictFDerivAt_implicitFunction one_ne_zero hi).hasFDerivAt.hasDerivAt
  · exact (hf.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ e => e.trans h0
  · simpa only [h0] using hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi

/-- Start with a simple zero and a given total derivative. Both the path
and its velocity follow from the hypotheses on the field. -/
theorem exists_motion (hf : ContDiffAt ℝ 1 F (t, x)) (h0 : F (t, x) = 0)
    (hd : HasFDerivAt F A (t, x)) (h : jacobian (spatial A) ≠ 0) :
    ∃ (r : ℝ → Plane) (v : Plane), r t = x ∧ Motion F r t A v ∧ ContDiffAt ℝ 1 r t ∧
      (∀ᶠ z in 𝓝 (t, x), F z = 0 ↔ r z.1 = z.2) := by
  obtain ⟨r, hr⟩ := motion_with_inverse hf h0 hd h
  exact ⟨r, _, hr⟩

/-- The same existence result with the derivative read directly from the field. -/
theorem exists_motion_fderiv (hf : ContDiffAt ℝ 1 F (t, x)) (h0 : F (t, x) = 0)
    (h : jacobian (spatial (fderiv ℝ F (t, x))) ≠ 0) :
    ∃ (r : ℝ → Plane) (v : Plane), r t = x ∧ Motion F r t (fderiv ℝ F (t, x)) v ∧
      ContDiffAt ℝ 1 r t ∧ (∀ᶠ z in 𝓝 (t, x), F z = 0 ↔ r z.1 = z.2) :=
  exists_motion hf h0 (hf.differentiableAt one_ne_zero).hasFDerivAt h

/-- Any continuous path of zeros through the given event agrees with the
local graph for all sufficiently close times. -/
theorem path_unique {r q : ℝ → Plane}
    (graph : ∀ᶠ z in 𝓝 (t, x), F z = 0 ↔ r z.1 = z.2)
    (hc : ContinuousAt q t) (hx : q t = x) (hz : ∀ᶠ u in 𝓝 t, F (u, q u) = 0) :
    r =ᶠ[𝓝 t] q := by
  have ht : Tendsto (fun u => (u, q u)) (𝓝 t) (𝓝 (t, x)) := by
    rw [← hx]
    exact continuousAt_id.prodMk hc
  filter_upwards [ht.eventually graph, hz] with u he hu
  exact he.mp hu

/-- For the field `(2x + y, y - 2bt)` the local construction gives the
straight trajectory through the origin with velocity `(-b, 2b)`. -/
theorem tilted_continuation (b : ℝ) :
    ∃ r : ℝ → Plane, r 0 = 0 ∧ Motion (tilted 1 b) r 0 (tilted 1 b) (-b, 2 * b) ∧
      (r =ᶠ[𝓝 0] fun u => u • ((-b, 2 * b) : Plane)) := by
  obtain ⟨det, straight, _⟩ := tilted_positive b
  have hd : jacobian (spatial (tilted 1 b)) ≠ 0 := by rw [det]; norm_num
  obtain ⟨r, v, hr, m, _, graph⟩ := exists_motion (t := 0) (x := 0)
    (tilted 1 b).contDiff.contDiffAt (map_zero (tilted 1 b)) (tilted 1 b).hasFDerivAt hd
  have hv : v = (-b, 2 * b) := velocity_unique hd (m.velocity.trans straight.velocity.symm)
  exact ⟨r, hr, hv ▸ m, path_unique graph straight.path.continuousAt (by simp) straight.zero⟩

end PhyslibColdAtoms.ZeroMotion
