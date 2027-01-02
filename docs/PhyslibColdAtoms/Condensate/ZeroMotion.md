# Motion of a simple zero in the plane

Module `PhyslibColdAtoms.Condensate.ZeroMotion`, source [`PhyslibColdAtoms/Condensate/ZeroMotion.lean`](../../../PhyslibColdAtoms/Condensate/ZeroMotion.lean).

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

### `PhyslibColdAtoms.ZeroMotion.Plane`

Coordinates in a right-handed plane, also used for real and imaginary parts.

```lean
abbrev PhyslibColdAtoms.ZeroMotion.Plane : Type
```

Definition:

```lean
abbrev Plane := ℝ × ℝ
```

### `PhyslibColdAtoms.ZeroMotion.spatial`

The spatial derivative obtained by holding the time fixed.

```lean
def PhyslibColdAtoms.ZeroMotion.spatial
  (A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def spatial (A : (ℝ × Plane) →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  A.comp (ContinuousLinearMap.inr ℝ ℝ Plane)
```

### `PhyslibColdAtoms.ZeroMotion.jacobian`

Signed area of the two columns in the order x, y.

```lean
def PhyslibColdAtoms.ZeroMotion.jacobian
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) : ℝ
```

Definition:

```lean
def jacobian (J : Plane →L[ℝ] Plane) : ℝ :=
  (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1
```

### `PhyslibColdAtoms.ZeroMotion.turn`

A positive quarter turn, multiplication by the imaginary unit.

```lean
def PhyslibColdAtoms.ZeroMotion.turn (p : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def turn (p : Plane) : Plane := (-p.2, p.1)
```

### `PhyslibColdAtoms.ZeroMotion.Motion`

The field has derivative `A` at the event. Its zero follows the given
path locally, with instantaneous velocity `v`.

```lean
structure PhyslibColdAtoms.ZeroMotion.Motion
  (F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (r : ℝ → PhyslibColdAtoms.ZeroMotion.Plane) (t : ℝ)
  (A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane)
  (v : PhyslibColdAtoms.ZeroMotion.Plane) : Prop
```

Definition:

```lean
structure Motion (F : ℝ × Plane → Plane) (r : ℝ → Plane) (t : ℝ)
    (A : (ℝ × Plane) →L[ℝ] Plane) (v : Plane) : Prop where
  field : HasFDerivAt F A (t, r t)
  path : HasDerivAt r v t
  zero : ∀ᶠ u in 𝓝 t, F (u, r u) = 0
```

### `PhyslibColdAtoms.ZeroMotion.Motion.velocity`

The chain rule fixes the image of the velocity even in the singular case.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Motion.velocity
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {r : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v : PhyslibColdAtoms.ZeroMotion.Plane} (m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v) :
  (PhyslibColdAtoms.ZeroMotion.spatial A) v = -A (1, 0)
```

Hypotheses:

- `m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v`

### `PhyslibColdAtoms.ZeroMotion.velocity_unique`

At a simple zero, equal images imply equal velocities.

```lean
theorem PhyslibColdAtoms.ZeroMotion.velocity_unique {v w : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) (e : J v = J w) : v = w
```

Hypotheses:

- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `e : J v = J w`

### `PhyslibColdAtoms.ZeroMotion.response`

Velocity change due to `-b R J eₓ` in the time derivative. Use this
formula only for nonzero Jacobian determinant.

```lean
def PhyslibColdAtoms.ZeroMotion.response
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def response (J : Plane →L[ℝ] Plane) (b : ℝ) : Plane :=
  (-(b * ((J (1, 0)).1 * (J (0, 1)).1 + (J (1, 0)).2 * (J (0, 1)).2)) / jacobian J,
    b * ((J (1, 0)).1 ^ 2 + (J (1, 0)).2 ^ 2) / jacobian J)
```

### `PhyslibColdAtoms.ZeroMotion.response_smul`

The response scales with the signed perturbation.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_smul
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) (a b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.response J (a * b) = a • PhyslibColdAtoms.ZeroMotion.response J b
```

### `PhyslibColdAtoms.ZeroMotion.response_add`

Superposition of perturbations in the same direction.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_add
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) (a b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.response J (a + b) =
    PhyslibColdAtoms.ZeroMotion.response J a + PhyslibColdAtoms.ZeroMotion.response J b
```

### `PhyslibColdAtoms.ZeroMotion.response_solves`

The two components solve the linear equation for a simple zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_solves
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) (b : ℝ) :
  J (PhyslibColdAtoms.ZeroMotion.response J b) = b • PhyslibColdAtoms.ZeroMotion.turn (J (1, 0))
```

Hypotheses:

- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.Motion.difference`

Subtracting the two chain rules needs only a common spatial derivative.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Motion.difference
  {F G : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {r q : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {A B : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v w : PhyslibColdAtoms.ZeroMotion.Plane} (m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v)
  (n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w)
  (hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A) :
  (PhyslibColdAtoms.ZeroMotion.spatial A) (w - v) = -(B (1, 0) - A (1, 0))
```

Hypotheses:

- `m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v`
- `n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w`
- `hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A`

### `PhyslibColdAtoms.ZeroMotion.Motion.response_eq`

The change of velocity is second minus first. Only the specified
first derivatives and a simple zero are needed, irrespective of the field law.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Motion.response_eq
  {F G : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {r q : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {t b : ℝ}
  {A B : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v w : PhyslibColdAtoms.ZeroMotion.Plane} (m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v)
  (n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w)
  (hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A)
  (h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0)
  (ht :
    B (1, 0) - A (1, 0) =
      -(b • PhyslibColdAtoms.ZeroMotion.turn ((PhyslibColdAtoms.ZeroMotion.spatial A) (1, 0)))) :
  w - v = PhyslibColdAtoms.ZeroMotion.response (PhyslibColdAtoms.ZeroMotion.spatial A) b
```

Hypotheses:

- `m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v`
- `n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w`
- `hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0`
- `ht : B (1, 0) - A (1, 0) = -(b • PhyslibColdAtoms.ZeroMotion.turn ((PhyslibColdAtoms.ZeroMotion.spatial A) (1, 0)))`

### `PhyslibColdAtoms.ZeroMotion.linear_motion`

A straight path of zeros of a linear field through the origin.

```lean
theorem PhyslibColdAtoms.ZeroMotion.linear_motion
  {A : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v : PhyslibColdAtoms.ZeroMotion.Plane} (h : A (1, v) = 0) :
  PhyslibColdAtoms.ZeroMotion.Motion (⇑A) (fun u => u • v) 0 A v
```

Hypotheses:

- `h : A (1, v) = 0`

### `PhyslibColdAtoms.ZeroMotion.tilted`

The family `(2x + y, s y - 2bt)`. Changing the sign of `s` reverses
orientation. The shear gives a nonzero change along x as well as along y.

```lean
def PhyslibColdAtoms.ZeroMotion.tilted (s b : ℝ) :
  ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def tilted (s b : ℝ) : (ℝ × Plane) →L[ℝ] Plane :=
  let t := ContinuousLinearMap.fst ℝ ℝ Plane
  let p := ContinuousLinearMap.snd ℝ ℝ Plane
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  ((2 : ℝ) • x + y).prod (s • y - (2 * b) • t)
```

### `PhyslibColdAtoms.ZeroMotion.tilted_positive`

Positive orientation, with velocity `(-b, 2b)`.

```lean
theorem PhyslibColdAtoms.ZeroMotion.tilted_positive (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.jacobian
        (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted 1 b)) =
      2 ∧
    PhyslibColdAtoms.ZeroMotion.Motion (⇑(PhyslibColdAtoms.ZeroMotion.tilted 1 b))
        (fun u => u • (-b, 2 * b)) 0 (PhyslibColdAtoms.ZeroMotion.tilted 1 b) (-b, 2 * b) ∧
      PhyslibColdAtoms.ZeroMotion.response
          (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted 1 0)) b =
        (-b, 2 * b)
```

### `PhyslibColdAtoms.ZeroMotion.tilted_negative`

Negative orientation, with velocity `(b, -2b)`.

```lean
theorem PhyslibColdAtoms.ZeroMotion.tilted_negative (b : ℝ) :
  PhyslibColdAtoms.ZeroMotion.jacobian
        (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted (-1) b)) =
      -2 ∧
    PhyslibColdAtoms.ZeroMotion.Motion (⇑(PhyslibColdAtoms.ZeroMotion.tilted (-1) b))
        (fun u => u • (b, -(2 * b))) 0 (PhyslibColdAtoms.ZeroMotion.tilted (-1) b) (b, -(2 * b)) ∧
      PhyslibColdAtoms.ZeroMotion.response
          (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted (-1) 0)) b =
        (b, -(2 * b))
```

### `PhyslibColdAtoms.ZeroMotion.singular_example`

A field with only one independent component admits two different
velocities through the same zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.singular_example :
  PhyslibColdAtoms.ZeroMotion.jacobian
        (PhyslibColdAtoms.ZeroMotion.spatial (PhyslibColdAtoms.ZeroMotion.tilted 0 0)) =
      0 ∧
    PhyslibColdAtoms.ZeroMotion.Motion (⇑(PhyslibColdAtoms.ZeroMotion.tilted 0 0)) (fun u => u • 0)
        0 (PhyslibColdAtoms.ZeroMotion.tilted 0 0) 0 ∧
      PhyslibColdAtoms.ZeroMotion.Motion (⇑(PhyslibColdAtoms.ZeroMotion.tilted 0 0))
        (fun u => u • (1, -2)) 0 (PhyslibColdAtoms.ZeroMotion.tilted 0 0) (1, -2)
```
