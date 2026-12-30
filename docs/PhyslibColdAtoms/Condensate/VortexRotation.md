# Rotation of two vortices of equal circulation

Module `PhyslibColdAtoms.Condensate.VortexRotation`, source [`PhyslibColdAtoms/Condensate/VortexRotation.lean`](../../../PhyslibColdAtoms/Condensate/VortexRotation.lean).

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

### `PhyslibColdAtoms.PointVortex.IsPair`

Two distinct vortices, each carried by the other with the same signed circulation.

```lean
structure PhyslibColdAtoms.PointVortex.IsPair (Γ : ℝ) (x y : ℝ → ℂ) : Prop
```

Definition:

```lean
structure IsPair (Γ : ℝ) (x y : ℝ → ℂ) : Prop where
  apart : ∀ t, x t ≠ y t
  first : ∀ t, HasDerivAt x (velocity Γ (x t - y t)) t
  second : ∀ t, HasDerivAt y (velocity Γ (y t - x t)) t
```

### `PhyslibColdAtoms.PointVortex.IsPair.midpoint`

The midpoint stays fixed.

```lean
theorem PhyslibColdAtoms.PointVortex.IsPair.midpoint {Γ : ℝ} {x y : ℝ → ℂ}
  (h : PhyslibColdAtoms.PointVortex.IsPair Γ x y) (t : ℝ) : (x t + y t) / 2 = (x 0 + y 0) / 2
```

Hypotheses:

- `h : PhyslibColdAtoms.PointVortex.IsPair Γ x y`

### `PhyslibColdAtoms.PointVortex.IsPair.distance`

The separation can turn, but its length stays fixed.

```lean
theorem PhyslibColdAtoms.PointVortex.IsPair.distance {Γ : ℝ} {x y : ℝ → ℂ}
  (h : PhyslibColdAtoms.PointVortex.IsPair Γ x y) (t : ℝ) : ‖x t - y t‖ = ‖x 0 - y 0‖
```

Hypotheses:

- `h : PhyslibColdAtoms.PointVortex.IsPair Γ x y`

### `PhyslibColdAtoms.PointVortex.angularVelocity`

Angular velocity in radians per unit time for full separation d > 0.

```lean
def PhyslibColdAtoms.PointVortex.angularVelocity (Γ d : ℝ) : ℝ
```

Definition:

```lean
noncomputable def angularVelocity (Γ d : ℝ) : ℝ := Γ / (Real.pi * d ^ 2)
```

### `PhyslibColdAtoms.PointVortex.orbit`

Rotated displacement from the centre. The other vortex has the opposite displacement.

```lean
def PhyslibColdAtoms.PointVortex.orbit (Γ : ℝ) (u : ℂ) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def orbit (Γ : ℝ) (u : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (↑(t * angularVelocity Γ (2 * ‖u‖)) * Complex.I) * u
```

### `PhyslibColdAtoms.PointVortex.orbit_zero`

```lean
theorem PhyslibColdAtoms.PointVortex.orbit_zero (Γ : ℝ) (u : ℂ) :
  PhyslibColdAtoms.PointVortex.orbit Γ u 0 = u
```

### `PhyslibColdAtoms.PointVortex.norm_orbit`

The radius of the explicit orbit is constant.

```lean
theorem PhyslibColdAtoms.PointVortex.norm_orbit (Γ : ℝ) (u : ℂ) (t : ℝ) :
  ‖PhyslibColdAtoms.PointVortex.orbit Γ u t‖ = ‖u‖
```

### `PhyslibColdAtoms.PointVortex.rotating_pair`

For every initial midpoint c and nonzero offset u, the two rotating points solve
the equal-circulation equations at every real time.

```lean
theorem PhyslibColdAtoms.PointVortex.rotating_pair (Γ : ℝ) (c : ℂ) {u : ℂ} (hu : u ≠ 0) :
  PhyslibColdAtoms.PointVortex.IsPair Γ (fun t => c + PhyslibColdAtoms.PointVortex.orbit Γ u t)
    fun t => c - PhyslibColdAtoms.PointVortex.orbit Γ u t
```

Hypotheses:

- `hu : u ≠ 0`
