# Exchanging two simple zeros between identical observations

Module `PhyslibColdAtoms.Condensate.ZeroExchange`, source [`PhyslibColdAtoms/Condensate/ZeroExchange.lean`](../../../PhyslibColdAtoms/Condensate/ZeroExchange.lean).

## Overview

In complex notation take the field z² − p² with p on the unit circle.
In one history p stays at 1. In the other it travels anticlockwise through
half a turn in unit time. In both, the two simple zeros keep the same
orientation. Both observed fields agree at times zero and one, yet the
zero that started on the right ends on opposite sides in the two histories.

The obstruction applies to any deterministic estimate using just the two
endpoint fields. A sample halfway through distinguishes these two histories.
That observation alone need not distinguish arbitrary intervening motions.

## Key results

* `two_simple` gives all zeros, their separation and their determinants.
* `histories` exhibits both complete pairs of continuous simple zero paths.
* `follow` proves uniqueness of a continuous choice from its initial label.
* `same_endpoints` and `different_midpoint` compare the two fields.
* `endpoint_error` bounds the worst error from below by one unit of length.

### `PhyslibColdAtoms.ZeroMotion.Exchange.field`

The real and imaginary parts of z² − p².

```lean
def PhyslibColdAtoms.ZeroMotion.Exchange.field (p x : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def field (p x : Plane) : Plane :=
  (x.1*x.1 - x.2*x.2 - (p.1*p.1 - p.2*p.2), 2*(x.1*x.2) - 2*(p.1*p.2))
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.zeros`

The factorisation into the two squared distances shows exhaustiveness
even when expressed entirely in real coordinates.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.zeros (p x : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.Exchange.field p x = 0 ↔ x = p ∨ x = -p
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.determinant`

The determinant is four times the squared radius.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.determinant (p x : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ (PhyslibColdAtoms.ZeroMotion.Exchange.field p) x) =
    4 * (x.1 ^ 2 + x.2 ^ 2)
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.two_simple`

The two roots are distinct and both have positive determinant four
whenever p lies on the unit circle.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.two_simple {p : PhyslibColdAtoms.ZeroMotion.Plane}
  (unit : p.1 ^ 2 + p.2 ^ 2 = 1) :
  p ≠ -p ∧
    (∀ (x : PhyslibColdAtoms.ZeroMotion.Plane),
        PhyslibColdAtoms.ZeroMotion.Exchange.field p x = 0 ↔ x = p ∨ x = -p) ∧
      ∀ (x : PhyslibColdAtoms.ZeroMotion.Plane),
        PhyslibColdAtoms.ZeroMotion.Exchange.field p x = 0 →
          PhyslibColdAtoms.ZeroMotion.jacobian
              (fderiv ℝ (PhyslibColdAtoms.ZeroMotion.Exchange.field p) x) =
            4
```

Hypotheses:

- `unit : p.1 ^ 2 + p.2 ^ 2 = 1`

### `PhyslibColdAtoms.ZeroMotion.Exchange.follow`

A continuous choice cannot switch from p to −p without the scalar
product passing through zero. At either root that product is ±1.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.follow {p z : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  (hp : ContinuousOn p (Set.Icc 0 1)) (unit : ∀ t ∈ Set.Icc 0 1, (p t).1 ^ 2 + (p t).2 ^ 2 = 1)
  (hz : ContinuousOn z (Set.Icc 0 1))
  (zero : ∀ t ∈ Set.Icc 0 1, PhyslibColdAtoms.ZeroMotion.Exchange.field (p t) (z t) = 0)
  (start : z 0 = p 0) : Set.EqOn z p (Set.Icc 0 1)
```

Hypotheses:

- `hp : ContinuousOn p (Set.Icc 0 1)`
- `unit : ∀ t ∈ Set.Icc 0 1, (p t).1 ^ 2 + (p t).2 ^ 2 = 1`
- `hz : ContinuousOn z (Set.Icc 0 1)`
- `zero : ∀ t ∈ Set.Icc 0 1, PhyslibColdAtoms.ZeroMotion.Exchange.field (p t) (z t) = 0`
- `start : z 0 = p 0`

### `PhyslibColdAtoms.ZeroMotion.Exchange.right`

The fixed positive-axis point.

```lean
def PhyslibColdAtoms.ZeroMotion.Exchange.right : PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def right : Plane := (1,0)
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.turnPath`

A half turn in unit time. The other root is its negative.

```lean
def PhyslibColdAtoms.ZeroMotion.Exchange.turnPath (t : ℝ) : PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def turnPath (t : ℝ) : Plane := (Real.cos (Real.pi*t), Real.sin (Real.pi*t))
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.continuous_turn`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.continuous_turn :
  Continuous PhyslibColdAtoms.ZeroMotion.Exchange.turnPath
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.turn_unit`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.turn_unit (t : ℝ) :
  (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath t).1 ^ 2 +
      (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath t).2 ^ 2 =
    1
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.histories`

Each of the two histories has exactly the two displayed continuous
branches. Both branches are simple at every time.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.histories (p : ℝ → PhyslibColdAtoms.ZeroMotion.Plane) :
  p ∈
      {fun x => PhyslibColdAtoms.ZeroMotion.Exchange.right,
        PhyslibColdAtoms.ZeroMotion.Exchange.turnPath} →
    Continuous p ∧
      (Continuous fun t => -p t) ∧
        ∀ (t : ℝ),
          p t ≠ -p t ∧
            (∀ (x : PhyslibColdAtoms.ZeroMotion.Plane),
                PhyslibColdAtoms.ZeroMotion.Exchange.field (p t) x = 0 ↔ x = p t ∨ x = -p t) ∧
              ∀ (x : PhyslibColdAtoms.ZeroMotion.Plane),
                PhyslibColdAtoms.ZeroMotion.Exchange.field (p t) x = 0 →
                  PhyslibColdAtoms.ZeroMotion.jacobian
                      (fderiv ℝ (PhyslibColdAtoms.ZeroMotion.Exchange.field (p t)) x) =
                    4
```

Hypotheses:

- `p ∈ {fun x => PhyslibColdAtoms.ZeroMotion.Exchange.right, PhyslibColdAtoms.ZeroMotion.Exchange.turnPath}`

### `PhyslibColdAtoms.ZeroMotion.Exchange.turn_ends`

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.turn_ends :
  PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 0 = PhyslibColdAtoms.ZeroMotion.Exchange.right ∧
    PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 1 = -PhyslibColdAtoms.ZeroMotion.Exchange.right
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.same_endpoints`

The whole fields agree at both endpoints, including away from the roots.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.same_endpoints :
  PhyslibColdAtoms.ZeroMotion.Exchange.field (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 0) =
      PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right ∧
    PhyslibColdAtoms.ZeroMotion.Exchange.field (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 1) =
      PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.different_midpoint`

The very centre of the domain already separates the histories at the midpoint.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.different_midpoint :
  PhyslibColdAtoms.ZeroMotion.Exchange.field (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath (1 / 2))
      0 ≠
    PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right 0
```

### `PhyslibColdAtoms.ZeroMotion.Exchange.pairing`

On the turning field a continuous zero starting on the right ends
on the left. On the stationary field it must stay on the right.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.pairing {z w : ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  (hz : ContinuousOn z (Set.Icc 0 1)) (hw : ContinuousOn w (Set.Icc 0 1))
  (fz :
    ∀ t ∈ Set.Icc 0 1,
      PhyslibColdAtoms.ZeroMotion.Exchange.field (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath t)
          (z t) =
        0)
  (fw :
    ∀ t ∈ Set.Icc 0 1,
      PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right (w t) =
        0)
  (z0 : z 0 = PhyslibColdAtoms.ZeroMotion.Exchange.right)
  (w0 : w 0 = PhyslibColdAtoms.ZeroMotion.Exchange.right) :
  z 1 = -PhyslibColdAtoms.ZeroMotion.Exchange.right ∧
    w 1 = PhyslibColdAtoms.ZeroMotion.Exchange.right
```

Hypotheses:

- `hz : ContinuousOn z (Set.Icc 0 1)`
- `hw : ContinuousOn w (Set.Icc 0 1)`
- `fz : ∀ t ∈ Set.Icc 0 1, PhyslibColdAtoms.ZeroMotion.Exchange.field (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath t) (z t) = 0`
- `fw : ∀ t ∈ Set.Icc 0 1, PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right (w t) = 0`
- `z0 : z 0 = PhyslibColdAtoms.ZeroMotion.Exchange.right`
- `w0 : w 0 = PhyslibColdAtoms.ZeroMotion.Exchange.right`

### `PhyslibColdAtoms.ZeroMotion.Exchange.endpoint_error`

Every estimate of the endpoint of the zero starting on the right
using the two observed fields alone errs by at least one in one history.
Distances use the maximum norm.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Exchange.endpoint_error
  (estimate :
    (PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane) →
      (PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane) →
        PhyslibColdAtoms.ZeroMotion.Plane) :
  1 ≤
      dist
        (estimate
          (PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right)
          (PhyslibColdAtoms.ZeroMotion.Exchange.field PhyslibColdAtoms.ZeroMotion.Exchange.right))
        PhyslibColdAtoms.ZeroMotion.Exchange.right ∨
    1 ≤
      dist
        (estimate
          (PhyslibColdAtoms.ZeroMotion.Exchange.field
            (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 0))
          (PhyslibColdAtoms.ZeroMotion.Exchange.field
            (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 1)))
        (PhyslibColdAtoms.ZeroMotion.Exchange.turnPath 1)
```
