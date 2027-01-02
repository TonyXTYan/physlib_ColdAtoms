# Density curvature at a moving zero

Module `PhyslibColdAtoms.Condensate.ZeroDensity`, source [`PhyslibColdAtoms/Condensate/ZeroDensity.lean`](../../../PhyslibColdAtoms/Condensate/ZeroDensity.lean).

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

### `PhyslibColdAtoms.ZeroMotion.density`

Squared complex modulus of the two components at a spatial point.

```lean
def PhyslibColdAtoms.ZeroMotion.density
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (x : PhyslibColdAtoms.ZeroMotion.Plane) : ℝ
```

Definition:

```lean
def density (f : Plane → Plane) (x : Plane) : ℝ :=
  ‖(⟨(f x).1, (f x).2⟩ : ℂ)‖ ^ 2
```

### `PhyslibColdAtoms.ZeroMotion.hessian`

Differentiate the directional derivative of the density in a second
direction. The directions need not be coordinate axes.

```lean
def PhyslibColdAtoms.ZeroMotion.hessian
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (x u v : PhyslibColdAtoms.ZeroMotion.Plane) : ℝ
```

Definition:

```lean
def hessian (f : Plane → Plane) (x u v : Plane) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (density f) y u) x v
```

### `PhyslibColdAtoms.ZeroMotion.formDet`

Determinant of a form on the ordered pair of coordinate vectors.

```lean
def PhyslibColdAtoms.ZeroMotion.formDet
  (H : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane → ℝ) : ℝ
```

Definition:

```lean
def formDet (H : Plane → Plane → ℝ) : ℝ :=
  H (1, 0) (1, 0) * H (0, 1) (0, 1) - H (1, 0) (0, 1) * H (0, 1) (1, 0)
```

### `PhyslibColdAtoms.ZeroMotion.curvature`

Twice the Euclidean inner product of the two images under `J`.

```lean
def PhyslibColdAtoms.ZeroMotion.curvature
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane)
  (u v : PhyslibColdAtoms.ZeroMotion.Plane) : ℝ
```

Definition:

```lean
def curvature (J : Plane →L[ℝ] Plane) (u v : Plane) : ℝ :=
  2 * ((J u).1 * (J v).1 + (J u).2 * (J v).2)
```

### `PhyslibColdAtoms.ZeroMotion.hessian_eq`

At a zero, the actual second derivative of the density is twice the
Gram form of the first derivative of the field.

```lean
theorem PhyslibColdAtoms.ZeroMotion.hessian_eq
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0) (hd : HasFDerivAt f J x) :
  PhyslibColdAtoms.ZeroMotion.hessian f x = PhyslibColdAtoms.ZeroMotion.curvature J
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f x`
- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`

### `PhyslibColdAtoms.ZeroMotion.curvature_det`

The determinant loses the orientation when passing to density.

```lean
theorem PhyslibColdAtoms.ZeroMotion.curvature_det
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.formDet (PhyslibColdAtoms.ZeroMotion.curvature J) =
    4 * PhyslibColdAtoms.ZeroMotion.jacobian J ^ 2
```

### `PhyslibColdAtoms.ZeroMotion.hessian_det`

Determinant of the density Hessian at a zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.hessian_det
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0) (hd : HasFDerivAt f J x) :
  PhyslibColdAtoms.ZeroMotion.formDet (PhyslibColdAtoms.ZeroMotion.hessian f x) =
    4 * PhyslibColdAtoms.ZeroMotion.jacobian J ^ 2
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f x`
- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`

### `PhyslibColdAtoms.ZeroMotion.hessian_pos`

At a simple zero the density has positive curvature in every nonzero direction.

```lean
theorem PhyslibColdAtoms.ZeroMotion.hessian_pos
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) {u : PhyslibColdAtoms.ZeroMotion.Plane}
  (hu : u ≠ 0) : 0 < PhyslibColdAtoms.ZeroMotion.hessian f x u u
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f x`
- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `hu : u ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.response_curvature`

Recover both velocity components using density curvature and the signed
Jacobian determinant.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_curvature
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.response J b =
    (b / (2 * PhyslibColdAtoms.ZeroMotion.jacobian J)) •
      (-PhyslibColdAtoms.ZeroMotion.curvature J (1, 0) (0, 1),
        PhyslibColdAtoms.ZeroMotion.curvature J (1, 0) (1, 0))
```

### `PhyslibColdAtoms.ZeroMotion.response_hessian`

The orientation is a separate input to the formula that uses only
density derivatives for the shape of the core.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_hessian
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.response J b =
    ((PhyslibColdAtoms.ZeroMotion.jacobian J).sign * b /
        √(PhyslibColdAtoms.ZeroMotion.formDet (PhyslibColdAtoms.ZeroMotion.hessian f x))) •
      (-PhyslibColdAtoms.ZeroMotion.hessian f x (1, 0) (0, 1),
        PhyslibColdAtoms.ZeroMotion.hessian f x (1, 0) (1, 0))
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f x`
- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.Motion.slice`

The spatial derivative of a time slice at a moving zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Motion.slice
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {r : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v : PhyslibColdAtoms.ZeroMotion.Plane} (m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v) :
  HasFDerivAt (fun y => F (t, y)) (PhyslibColdAtoms.ZeroMotion.spatial A) (r t)
```

Hypotheses:

- `m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v`

### `PhyslibColdAtoms.ZeroMotion.Motion.density_response`

For two differentiable paths with common spatial derivative and the
prescribed difference of time derivatives, use the density of the first field
at the instant of comparison. This does not assert a finite-time displacement.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Motion.density_response
  {F G : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {r q : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {t b : ℝ}
  {A B : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v w : PhyslibColdAtoms.ZeroMotion.Plane} (m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v)
  (n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w)
  (hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A)
  (h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0)
  (ht :
    B (1, 0) - A (1, 0) =
      -(b • PhyslibColdAtoms.ZeroMotion.turn ((PhyslibColdAtoms.ZeroMotion.spatial A) (1, 0))))
  (hf : ContDiffAt ℝ 2 (fun y => F (t, y)) (r t)) :
  have H := PhyslibColdAtoms.ZeroMotion.hessian (fun y => F (t, y)) (r t);
  w - v =
    ((PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A)).sign * b /
        √(PhyslibColdAtoms.ZeroMotion.formDet H)) •
      (-H (1, 0) (0, 1), H (1, 0) (1, 0))
```

Hypotheses:

- `m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v`
- `n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w`
- `hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0`
- `ht : B (1, 0) - A (1, 0) = -(b • PhyslibColdAtoms.ZeroMotion.turn ((PhyslibColdAtoms.ZeroMotion.spatial A) (1, 0)))`
- `hf : ContDiffAt ℝ 2 (fun y => F (t, y)) (r t)`

### `PhyslibColdAtoms.ZeroMotion.multiply`

Multiply a field by a fixed complex number in real coordinates.

```lean
def PhyslibColdAtoms.ZeroMotion.multiply (z : ℂ) :
  PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def multiply (z : ℂ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (z.re • x - z.im • y).prod (z.im • x + z.re • y)
```

### `PhyslibColdAtoms.ZeroMotion.jacobian_multiply`

A constant complex multiplier changes the signed area by its squared modulus.

```lean
theorem PhyslibColdAtoms.ZeroMotion.jacobian_multiply (z : ℂ)
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.multiply z ∘SL J) =
    ‖z‖ ^ 2 * PhyslibColdAtoms.ZeroMotion.jacobian J
```

### `PhyslibColdAtoms.ZeroMotion.curvature_multiply`

The same scale factor multiplies every entry of the curvature.

```lean
theorem PhyslibColdAtoms.ZeroMotion.curvature_multiply (z : ℂ)
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane)
  (u v : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.curvature (PhyslibColdAtoms.ZeroMotion.multiply z ∘SL J) u v =
    ‖z‖ ^ 2 * PhyslibColdAtoms.ZeroMotion.curvature J u v
```

### `PhyslibColdAtoms.ZeroMotion.response_invariant`

Neither a constant phase rotation nor a nonzero constant rescaling
changes the velocity response of a simple zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_invariant
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {z : ℂ}
  (hz : z ≠ 0) (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.response (PhyslibColdAtoms.ZeroMotion.multiply z ∘SL J) b =
    PhyslibColdAtoms.ZeroMotion.response J b
```

Hypotheses:

- `hz : z ≠ 0`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.circular`

For equal axial curvatures and no mixed term the response is transverse,
of magnitude `|b|`, and reverses with orientation.

```lean
theorem PhyslibColdAtoms.ZeroMotion.circular
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0)
  (he :
    PhyslibColdAtoms.ZeroMotion.curvature J (1, 0) (1, 0) =
      PhyslibColdAtoms.ZeroMotion.curvature J (0, 1) (0, 1))
  (hz : PhyslibColdAtoms.ZeroMotion.curvature J (1, 0) (0, 1) = 0) (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.response J b = (0, (PhyslibColdAtoms.ZeroMotion.jacobian J).sign * b)
```

Hypotheses:

- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `he : PhyslibColdAtoms.ZeroMotion.curvature J (1, 0) (1, 0) = PhyslibColdAtoms.ZeroMotion.curvature J (0, 1) (0, 1)`
- `hz : PhyslibColdAtoms.ZeroMotion.curvature J (1, 0) (0, 1) = 0`

### `PhyslibColdAtoms.ZeroMotion.tilted_hessian`

The tilted family gives a mixed derivative of four. Its density
curvature depends on the square of the orientation parameter.

```lean
theorem PhyslibColdAtoms.ZeroMotion.tilted_hessian (s : ℝ) :
  have H :=
    PhyslibColdAtoms.ZeroMotion.hessian (fun y => (PhyslibColdAtoms.ZeroMotion.tilted s 0) (0, y))
      0;
  H (1, 0) (1, 0) = 8 ∧ H (1, 0) (0, 1) = 4 ∧ H (0, 1) (0, 1) = 2 * (1 + s ^ 2)
```

### `PhyslibColdAtoms.ZeroMotion.tilted_response`

The tilted cores have determinant `2s` and transverse response `2/s`
to a unit perturbation. A small determinant can make the formula ill-conditioned.

```lean
theorem PhyslibColdAtoms.ZeroMotion.tilted_response {s : ℝ} (hs : s ≠ 0) :
  PhyslibColdAtoms.ZeroMotion.jacobian
        (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted s 0)) =
      2 * s ∧
    PhyslibColdAtoms.ZeroMotion.response
        (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted s 0)) 1 =
      (-(1 / s), 2 / s)
```

Hypotheses:

- `hs : s ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.near_singular`

For every positive tolerance there is a simple zero with determinant
below that tolerance and transverse response above its reciprocal.

```lean
theorem PhyslibColdAtoms.ZeroMotion.near_singular {ε : ℝ} (hε : 0 < ε) :
  ∃ L,
    0 < PhyslibColdAtoms.ZeroMotion.jacobian L ∧
      PhyslibColdAtoms.ZeroMotion.jacobian L < ε ∧
        1 / ε < (PhyslibColdAtoms.ZeroMotion.response L 1).2
```

Hypotheses:

- `hε : 0 < ε`
