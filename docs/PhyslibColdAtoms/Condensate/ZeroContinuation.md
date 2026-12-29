# Local continuation of a simple zero

Module `PhyslibColdAtoms.Condensate.ZeroContinuation`, source [`PhyslibColdAtoms/Condensate/ZeroContinuation.lean`](../../../PhyslibColdAtoms/Condensate/ZeroContinuation.lean).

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

### `PhyslibColdAtoms.ZeroMotion.invertible_of_jacobian`

A nonzero two-dimensional Jacobian determinant suffices for invertibility
as a continuous linear map.

```lean
theorem PhyslibColdAtoms.ZeroMotion.invertible_of_jacobian
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) : J.IsInvertible
```

Hypotheses:

- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.motion_with_inverse`

A simple zero of a jointly C¹ field lies on a local C¹ path. The last
equivalence describes all zeros in a spacetime neighbourhood of `(t, x)`.
The motion has the velocity obtained by solving the differentiated equation.

```lean
theorem PhyslibColdAtoms.ZeroMotion.motion_with_inverse
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hf : ContDiffAt ℝ 1 F (t, x)) (h0 : F (t, x) = 0) (hd : HasFDerivAt F A (t, x))
  (h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0) :
  ∃ r,
    r t = x ∧
      PhyslibColdAtoms.ZeroMotion.Motion F r t A
          (-(PhyslibColdAtoms.ZeroMotion.spatial A).inverse (A (1, 0))) ∧
        ContDiffAt ℝ 1 r t ∧
          ∀ᶠ (z : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) in nhds (t, x), F z = 0 ↔ r z.1 = z.2
```

Hypotheses:

- `hf : ContDiffAt ℝ 1 F (t, x)`
- `h0 : F (t, x) = 0`
- `hd : HasFDerivAt F A (t, x)`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.exists_motion`

Start with a simple zero and a given total derivative. Both the path
and its velocity follow from the hypotheses on the field.

```lean
theorem PhyslibColdAtoms.ZeroMotion.exists_motion
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hf : ContDiffAt ℝ 1 F (t, x)) (h0 : F (t, x) = 0) (hd : HasFDerivAt F A (t, x))
  (h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0) :
  ∃ r v,
    r t = x ∧
      PhyslibColdAtoms.ZeroMotion.Motion F r t A v ∧
        ContDiffAt ℝ 1 r t ∧
          ∀ᶠ (z : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) in nhds (t, x), F z = 0 ↔ r z.1 = z.2
```

Hypotheses:

- `hf : ContDiffAt ℝ 1 F (t, x)`
- `h0 : F (t, x) = 0`
- `hd : HasFDerivAt F A (t, x)`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.exists_motion_fderiv`

The same existence result with the derivative read directly from the field.

```lean
theorem PhyslibColdAtoms.ZeroMotion.exists_motion_fderiv
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (hf : ContDiffAt ℝ 1 F (t, x)) (h0 : F (t, x) = 0)
  (h :
    PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial (fderiv ℝ F (t, x))) ≠
      0) :
  ∃ r v,
    r t = x ∧
      PhyslibColdAtoms.ZeroMotion.Motion F r t (fderiv ℝ F (t, x)) v ∧
        ContDiffAt ℝ 1 r t ∧
          ∀ᶠ (z : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) in nhds (t, x), F z = 0 ↔ r z.1 = z.2
```

Hypotheses:

- `hf : ContDiffAt ℝ 1 F (t, x)`
- `h0 : F (t, x) = 0`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial (fderiv ℝ F (t, x))) ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.path_unique`

Any continuous path of zeros through the given event agrees with the
local graph for all sufficiently close times.

```lean
theorem PhyslibColdAtoms.ZeroMotion.path_unique
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  (graph : ∀ᶠ (z : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) in nhds (t, x), F z = 0 ↔ r z.1 = z.2)
  (hc : ContinuousAt q t) (hx : q t = x) (hz : ∀ᶠ (u : ℝ) in nhds t, F (u, q u) = 0) :
  r =ᶠ[nhds t] q
```

Hypotheses:

- `graph : ∀ᶠ (z : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) in nhds (t, x), F z = 0 ↔ r z.1 = z.2`
- `hc : ContinuousAt q t`
- `hx : q t = x`
- `hz : ∀ᶠ (u : ℝ) in nhds t, F (u, q u) = 0`

### `PhyslibColdAtoms.ZeroMotion.tilted_continuation`

For the field `(2x + y, y - 2bt)` the local construction gives the
straight trajectory through the origin with velocity `(-b, 2b)`.

```lean
theorem PhyslibColdAtoms.ZeroMotion.tilted_continuation (b : ℝ) :
  ∃ r,
    r 0 = 0 ∧
      PhyslibColdAtoms.ZeroMotion.Motion (⇑(PhyslibColdAtoms.ZeroMotion.tilted 1 b)) r 0
          (PhyslibColdAtoms.ZeroMotion.tilted 1 b) (-b, 2 * b) ∧
        r =ᶠ[nhds 0] fun u => u • (-b, 2 * b)
```
