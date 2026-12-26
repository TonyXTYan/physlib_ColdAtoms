# A unique zero inside a prescribed square

Module `PhyslibColdAtoms.Condensate.ZeroEnclosure`, source [`PhyslibColdAtoms/Condensate/ZeroEnclosure.lean`](../../../PhyslibColdAtoms/Condensate/ZeroEnclosure.lean).

## Overview

Start with a trial centre and a fixed approximate inverse of the spatial
derivative. Subtract the preconditioned field at every step. If the derivative
of this iteration has norm at most q < 1 throughout a closed square and its
first step fits within the remaining margin, the square contains exactly one
zero. The product norm is the maximum of the two coordinate magnitudes.

The derivative bound is uniform on the square. Checking only its centre or
four corners cannot supply that hypothesis. The iteration and error bounds
use real arithmetic.

## Key results

* `Enclosure.unique_zero` supplies a zero and excludes other zeros in the square.
* `Enclosure.error` bounds the distance to the zero by a residual at any trial point.
* `Enclosure.iterate_error` gives the geometric error bound after a fixed number of steps.
* `Enclosure.orientation` determines the determinant sign throughout the square.
* `Enclosure.continue_zero` starts a unique local path from the enclosed event.

### `PhyslibColdAtoms.ZeroMotion.improve`

An iteration with a fixed approximate inverse.

```lean
def PhyslibColdAtoms.ZeroMotion.improve
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane)
  (x : PhyslibColdAtoms.ZeroMotion.Plane) : PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def improve (f : Plane → Plane) (B : Plane →L[ℝ] Plane) (x : Plane) : Plane :=
  x - B (f x)
```

### `PhyslibColdAtoms.ZeroMotion.Enclosure`

All inequalities for a closed square of radius `r` about `c`.

```lean
structure PhyslibColdAtoms.ZeroMotion.Enclosure
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane)
  (c : PhyslibColdAtoms.ZeroMotion.Plane) (r q : ℝ) : Prop
```

Definition:

```lean
structure Enclosure (f : Plane → Plane) (B : Plane →L[ℝ] Plane) (c : Plane) (r q : ℝ) : Prop where
  radius : 0 ≤ r
  rate : 0 ≤ q
  strict : q < 1
  nonsingular : jacobian B ≠ 0
  initial : ‖B (f c)‖ ≤ (1 - q) * r
  diff : ∀ x ∈ closedBall c r, DifferentiableAt ℝ f x
  defect : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ Plane - B.comp (fderiv ℝ f x)‖ ≤ q
```

### `PhyslibColdAtoms.ZeroMotion.Enclosure.contracts`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.contracts
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c x y : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) (hx : x ∈ Metric.closedBall c r)
  (hy : y ∈ Metric.closedBall c r) :
  dist (PhyslibColdAtoms.ZeroMotion.improve f B x) (PhyslibColdAtoms.ZeroMotion.improve f B y) ≤
    q * dist x y
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`
- `hx : x ∈ Metric.closedBall c r`
- `hy : y ∈ Metric.closedBall c r`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.stays`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.stays
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) :
  Set.MapsTo (PhyslibColdAtoms.ZeroMotion.improve f B) (Metric.closedBall c r)
    (Metric.closedBall c r)
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.fixed`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.fixed
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c x : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) :
  Function.IsFixedPt (PhyslibColdAtoms.ZeroMotion.improve f B) x ↔ f x = 0
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.error`

The distance bound is valid at any trial point in the same square.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.error
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c x z : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) (hx : x ∈ Metric.closedBall c r)
  (hz : z ∈ Metric.closedBall c r) (zero : f z = 0) : dist x z ≤ ‖B (f x)‖ / (1 - q)
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`
- `hx : x ∈ Metric.closedBall c r`
- `hz : z ∈ Metric.closedBall c r`
- `zero : f z = 0`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.unique_zero`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.unique_zero
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) :
  ∃ z ∈ Metric.closedBall c r,
    f z = 0 ∧
      (∀ x ∈ Metric.closedBall c r, f x = 0 → x = z) ∧
        Filter.Tendsto (fun n => (PhyslibColdAtoms.ZeroMotion.improve f B)^[n] c) Filter.atTop
          (nhds z)
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.iterate_error`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.iterate_error
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c z : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) (hz : z ∈ Metric.closedBall c r)
  (zero : f z = 0) (n : ℕ) :
  dist ((PhyslibColdAtoms.ZeroMotion.improve f B)^[n] c) z ≤ q ^ n * (‖B (f c)‖ / (1 - q))
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`
- `hz : z ∈ Metric.closedBall c r`
- `zero : f z = 0`

### `PhyslibColdAtoms.ZeroMotion.jacobian_comp`

```lean
theorem PhyslibColdAtoms.ZeroMotion.jacobian_comp
  (P Q : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.jacobian (P ∘SL Q) =
    PhyslibColdAtoms.ZeroMotion.jacobian P * PhyslibColdAtoms.ZeroMotion.jacobian Q
```

### `PhyslibColdAtoms.ZeroMotion.positive_near_identity`

In the maximum norm, testing the two diagonals gives strict row
dominance with positive diagonal entries.

```lean
theorem PhyslibColdAtoms.ZeroMotion.positive_near_identity
  {L : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (small : ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - L‖ < 1) :
  0 < PhyslibColdAtoms.ZeroMotion.jacobian L
```

Hypotheses:

- `small : ‖ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane - L‖ < 1`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.orientation`

The derivative has the orientation of the approximate inverse everywhere
in the square, including at the enclosed zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.orientation
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c x : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) (hx : x ∈ Metric.closedBall c r) :
  0 < PhyslibColdAtoms.ZeroMotion.jacobian B * PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ f x)
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`
- `hx : x ∈ Metric.closedBall c r`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.simple`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.simple
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c x : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q) (hx : x ∈ Metric.closedBall c r) :
  PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ f x) ≠ 0
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure f B c r q`
- `hx : x ∈ Metric.closedBall c r`

### `PhyslibColdAtoms.ZeroMotion.Enclosure.continue_zero`

An enclosure at one time supplies the initial event for the local
motion. Joint smoothness is required near that event.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Enclosure.continue_zero
  {B : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {c : PhyslibColdAtoms.ZeroMotion.Plane} {r q : ℝ}
  {F : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  (a : PhyslibColdAtoms.ZeroMotion.Enclosure (fun p => F (t, p)) B c r q)
  (smooth : ∀ p ∈ Metric.closedBall c r, F (t, p) = 0 → ContDiffAt ℝ 1 F (t, p)) :
  ∃ z ∈ Metric.closedBall c r,
    (∀ p ∈ Metric.closedBall c r, F (t, p) = 0 ↔ p = z) ∧
      ∃ path v,
        path t = z ∧
          PhyslibColdAtoms.ZeroMotion.Motion F path t (fderiv ℝ F (t, z)) v ∧
            ∀ᶠ (p : ℝ × PhyslibColdAtoms.ZeroMotion.Plane) in nhds (t, z), F p = 0 ↔ path p.1 = p.2
```

Hypotheses:

- `a : PhyslibColdAtoms.ZeroMotion.Enclosure (fun p => F (t, p)) B c r q`
- `smooth : ∀ p ∈ Metric.closedBall c r, F (t, p) = 0 → ContDiffAt ℝ 1 F (t, p)`

### `PhyslibColdAtoms.ZeroMotion.translated`

Any translated identity with its zero in the square passes at rate
zero, including equality at the boundary.

```lean
theorem PhyslibColdAtoms.ZeroMotion.translated {c z : PhyslibColdAtoms.ZeroMotion.Plane} {r : ℝ}
  (hz : z ∈ Metric.closedBall c r) :
  PhyslibColdAtoms.ZeroMotion.Enclosure (fun x => x - z)
    (ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane) c r 0
```

Hypotheses:

- `hz : z ∈ Metric.closedBall c r`

### `PhyslibColdAtoms.ZeroMotion.sharp_rate`

At rate one the zero field meets the non-strict derivative and
residual bounds but every point is a zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.sharp_rate :
  have I := ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane;
  have g := fun x => 0;
  ‖I (g 0)‖ ≤ (1 - 1) * 1 ∧
    (∀ (x : PhyslibColdAtoms.ZeroMotion.Plane), ‖I - I ∘SL fderiv ℝ g x‖ ≤ 1) ∧
      ¬∃! x, x ∈ Metric.closedBall 0 1 ∧ g x = 0
```
