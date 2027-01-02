/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ZeroMotion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Sign

/-!
# Density curvature at a moving zero

## Overview

At a zero of a twice continuously differentiable complex field, the Hessian
of the density is twice the Gram matrix of the spatial derivative. All terms
with second derivatives of the field vanish because they multiply the field.
In particular a simple zero is a strict quadratic minimum to second order.

Consider two differentiable paths of zeros with the same spatial derivative
`J` at the instant of comparison. Write `D` for its determinant and `H` for
the density Hessian there. If the change in the partial time derivative of
the field is `-b R J eₓ`, a quarter turn of the first column times `-b`,
the change of velocity is `b (-Hxy, Hxx) / (2D)`. The density supplies
the magnitude of the determinant, but its sign is an additional input.

## Key results

* `hessian_eq`, `hessian_det` and `hessian_pos` give the second derivative,
  its determinant and positive definiteness at a simple zero.
* `Motion.density_response` relates the velocities to density derivatives.
* `response_invariant` covers constant phase rotations and nonzero rescalings.
* `circular` and `near_singular` compare isotropic and distorted cores.
-/

noncomputable section

namespace PhyslibColdAtoms.ZeroMotion

open Filter Topology

/-- Squared complex modulus of the two components at a spatial point. -/
def density (f : Plane → Plane) (x : Plane) : ℝ :=
  ‖(⟨(f x).1, (f x).2⟩ : ℂ)‖ ^ 2

/-- Differentiate the directional derivative of the density in a second
direction. The directions need not be coordinate axes. -/
def hessian (f : Plane → Plane) (x u v : Plane) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (density f) y u) x v

/-- Determinant of a form on the ordered pair of coordinate vectors. -/
def formDet (H : Plane → Plane → ℝ) : ℝ :=
  H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (1, 0) (0, 1) * H (0, 1) (1, 0)

/-- Twice the Euclidean inner product of the two images under `J`. -/
def curvature (J : Plane →L[ℝ] Plane) (u v : Plane) : ℝ :=
  2 * ((J u).1 * (J v).1 + (J u).2 * (J v).2)

variable {f : Plane → Plane} {x : Plane} {J : Plane →L[ℝ] Plane}

private theorem density_deriv (hf : DifferentiableAt ℝ f x) (u : Plane) :
    fderiv ℝ (density f) x u =
      2 * ((f x).1 * (fderiv ℝ f x u).1 + (f x).2 * (fderiv ℝ f x u).2) := by
  have a := hf.hasFDerivAt.fst
  have b := hf.hasFDerivAt.snd
  have h := ((a.mul a).add (b.mul b)).fderiv
  rw [show density f = (fun y => (f y).1) * (fun y => (f y).1) +
      (fun y => (f y).2) * (fun y => (f y).2) by
        ext; simp [density, Complex.sq_norm, Complex.normSq_apply], h]
  simp
  ring

/-- At a zero, the actual second derivative of the density is twice the
Gram form of the first derivative of the field. -/
theorem hessian_eq (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0)
    (hd : HasFDerivAt f J x) : hessian f x = curvature J := by
  funext u v
  have hdu : DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const u)
  have h := ((hd.fst.mul hdu.hasFDerivAt.fst).add
    (hd.snd.mul hdu.hasFDerivAt.snd)).const_mul (2 : ℝ)
  have he : (fun y => fderiv ℝ (density f) y u) =ᶠ[𝓝 x]
      (fun y => 2 * ((f y).1 * (fderiv ℝ f y u).1 + (f y).2 * (fderiv ℝ f y u).2)) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact density_deriv (hy.differentiableAt (by norm_num)) u
  unfold hessian
  rw [(h.congr_of_eventuallyEq he).fderiv]
  simp [h0, hd.fderiv, curvature, mul_add]

/-- The determinant loses the orientation when passing to density. -/
theorem curvature_det (J : Plane →L[ℝ] Plane) :
    formDet (curvature J) = 4 * jacobian J ^ 2 := by
  unfold formDet curvature jacobian
  ring

/-- Determinant of the density Hessian at a zero. -/
theorem hessian_det (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0)
    (hd : HasFDerivAt f J x) : formDet (hessian f x) = 4 * jacobian J ^ 2 := by
  rw [hessian_eq hf h0 hd, curvature_det]

private theorem curvature_pos (h : jacobian J ≠ 0) {u : Plane} (hu : u ≠ 0) :
    0 < curvature J u u := by
  have hn : J u ≠ 0 := fun hz => hu (velocity_unique h (hz.trans (map_zero J).symm))
  unfold curvature
  rcases eq_or_ne (J u).1 0 with ha | ha
  · have hb : (J u).2 ≠ 0 := fun hb => hn (Prod.ext ha hb)
    rw [ha, zero_mul, zero_add]
    exact mul_pos (by norm_num) (mul_self_pos.mpr hb)
  · exact mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg _))

/-- At a simple zero the density has positive curvature in every nonzero direction. -/
theorem hessian_pos (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0)
    (hd : HasFDerivAt f J x) (h : jacobian J ≠ 0) {u : Plane} (hu : u ≠ 0) :
    0 < hessian f x u u := by
  rw [hessian_eq hf h0 hd]
  exact curvature_pos h hu

/-- Recover both velocity components using density curvature and the signed
Jacobian determinant. -/
theorem response_curvature (J : Plane →L[ℝ] Plane) (b : ℝ) :
    response J b = (b / (2 * jacobian J)) •
      (-curvature J (1, 0) (0, 1), curvature J (1, 0) (1, 0)) := by
  ext <;> simp [response, curvature, div_eq_mul_inv] <;> ring

private theorem factor_sign {D : ℝ} (h : D ≠ 0) (b : ℝ) :
    b / (2 * D) = Real.sign D * b / Real.sqrt (4 * D ^ 2) := by
  rw [show 4 * D ^ 2 = (2 * D)^2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases h.lt_or_gt with hn | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

/-- The orientation is a separate input to the formula that uses only
density derivatives for the shape of the core. -/
theorem response_hessian (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0)
    (hd : HasFDerivAt f J x) (h : jacobian J ≠ 0) (b : ℝ) :
    response J b = (Real.sign (jacobian J) * b / Real.sqrt (formDet (hessian f x))) •
      (-hessian f x (1, 0) (0, 1), hessian f x (1, 0) (1, 0)) := by
  rw [hessian_eq hf h0 hd, curvature_det, ← factor_sign h, response_curvature]

variable {F G : ℝ × Plane → Plane} {r q : ℝ → Plane} {t b : ℝ}
  {A B : (ℝ × Plane) →L[ℝ] Plane} {v w : Plane}

/-- The spatial derivative of a time slice at a moving zero. -/
theorem Motion.slice (m : Motion F r t A v) :
    HasFDerivAt (fun y => F (t, y)) (spatial A) (r t) := by
  have e : HasFDerivAt (fun y : Plane => (t, y))
      (ContinuousLinearMap.inr ℝ ℝ Plane) (r t) := by
    exact (hasFDerivAt_const t (r t)).prodMk (hasFDerivAt_id _)
  exact m.field.comp (r t) e

/-- For two differentiable paths with common spatial derivative and the
prescribed difference of time derivatives, use the density of the first field
at the instant of comparison. This does not assert a finite-time displacement. -/
theorem Motion.density_response (m : Motion F r t A v) (n : Motion G q t B w)
    (hs : spatial B = spatial A) (h : jacobian (spatial A) ≠ 0)
    (ht : B (1, 0) - A (1, 0) = -(b • turn (spatial A (1, 0))))
    (hf : ContDiffAt ℝ 2 (fun y => F (t, y)) (r t)) :
    let H := hessian (fun y => F (t, y)) (r t)
    w - v = (Real.sign (jacobian (spatial A)) * b / Real.sqrt (formDet H)) •
      (-H (1, 0) (0, 1), H (1, 0) (1, 0)) := by
  rw [m.response_eq n hs h ht]
  exact response_hessian hf m.zero.self_of_nhds m.slice h b

/-- Multiply a field by a fixed complex number in real coordinates. -/
def multiply (z : ℂ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (z.re • x - z.im • y).prod (z.im • x + z.re • y)

/-- A constant complex multiplier changes the signed area by its squared modulus. -/
theorem jacobian_multiply (z : ℂ) (J : Plane →L[ℝ] Plane) :
    jacobian ((multiply z).comp J) = ‖z‖^2 * jacobian J := by
  simp [jacobian, multiply, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The same scale factor multiplies every entry of the curvature. -/
theorem curvature_multiply (z : ℂ) (J : Plane →L[ℝ] Plane) (u v : Plane) :
    curvature ((multiply z).comp J) u v = ‖z‖^2 * curvature J u v := by
  simp [curvature, multiply, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Neither a constant phase rotation nor a nonzero constant rescaling
changes the velocity response of a simple zero. -/
theorem response_invariant {z : ℂ} (hz : z ≠ 0) (h : jacobian J ≠ 0) (b : ℝ) :
    response ((multiply z).comp J) b = response J b := by
  rw [response_curvature, jacobian_multiply, curvature_multiply, curvature_multiply,
    response_curvature]
  have hn := norm_ne_zero_iff.mpr hz
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp

/-- For equal axial curvatures and no mixed term the response is transverse,
of magnitude `|b|`, and reverses with orientation. -/
theorem circular (h : jacobian J ≠ 0)
    (he : curvature J (1, 0) (1, 0) = curvature J (0, 1) (0, 1))
    (hz : curvature J (1, 0) (0, 1) = 0) (b : ℝ) :
    response J b = (0, Real.sign (jacobian J) * b) := by
  have hp : 0 < curvature J (1, 0) (1, 0) := curvature_pos h (by simp)
  have hd : 4 * jacobian J ^ 2 = curvature J (1, 0) (1, 0) ^ 2 := by
    rw [← curvature_det, formDet, hz, zero_mul, sub_zero, ← he, sq]
  rw [response_curvature, factor_sign h, hd, Real.sqrt_sq_eq_abs, abs_of_pos hp, hz]
  simp [Prod.smul_mk, div_mul_cancel₀ _ hp.ne']

/-- The tilted family gives a mixed derivative of four. Its density
curvature depends on the square of the orientation parameter. -/
theorem tilted_hessian (s : ℝ) :
    let H := hessian (fun y => tilted s 0 (0, y)) 0
    H (1, 0) (1, 0) = 8 ∧ H (1, 0) (0, 1) = 4 ∧ H (0, 1) (0, 1) = 2 * (1 + s ^ 2) := by
  let J := spatial (tilted s 0)
  have hh : hessian (fun y => tilted s 0 (0, y)) 0 = curvature J :=
    hessian_eq (f := ⇑J) J.contDiff.contDiffAt (map_zero J) J.hasFDerivAt
  dsimp only
  rw [hh]
  norm_num [J, curvature, spatial, tilted, sq]

/-- The tilted cores have determinant `2s` and transverse response `2/s`
to a unit perturbation. A small determinant can make the formula ill-conditioned. -/
theorem tilted_response {s : ℝ} (hs : s ≠ 0) :
    jacobian (spatial (tilted s 0)) = 2 * s ∧
    response (spatial (tilted s 0)) 1 = (-(1 / s), 2 / s) := by
  simp [response, jacobian, spatial, tilted, Prod.ext_iff]
  constructor <;> field_simp

/-- For every positive tolerance there is a simple zero with determinant
below that tolerance and transverse response above its reciprocal. -/
theorem near_singular {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Plane →L[ℝ] Plane, 0 < jacobian L ∧ jacobian L < ε ∧
      1 / ε < (response L 1).2 := by
  refine ⟨spatial (tilted (ε / 4) 0), ?_⟩
  obtain ⟨hd, hv⟩ := tilted_response (s := ε / 4) (by positivity)
  rw [hd, hv]
  change 0 < 2 * (ε / 4) ∧ 2 * (ε / 4) < ε ∧ 1 / ε < 2 / (ε / 4)
  exact ⟨by positivity, by linarith, by field_simp; norm_num⟩

end PhyslibColdAtoms.ZeroMotion
