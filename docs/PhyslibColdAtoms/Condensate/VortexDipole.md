# Translation of a point vortex dipole

Module `PhyslibColdAtoms.Condensate.VortexDipole`, source [`PhyslibColdAtoms/Condensate/VortexDipole.lean`](../../../PhyslibColdAtoms/Condensate/VortexDipole.lean).

Two point vortices of circulation `Γ` and `-Γ` in the unbounded plane travel together. Their
separation vector stays fixed. At distance `d > 0` their speed is `|Γ|/(2πd)` and their motion
is perpendicular to the line joining them.

We identify the plane with `ℂ`. Multiplication by `I` turns a vector anticlockwise through a
right angle, and `1 / conj r = r / ‖r‖²` away from the origin. In the point vortex model each
vortex moves with the velocity induced by the other. Reversing the circulation and the
displacement together leaves this velocity unchanged.

We assume this velocity law with no background flow, boundaries or dissipation. Deriving it
from the Gross–Pitaevskii equation for a condensate with finite cores lies outside this result.

## Reference

H. Aref, *Point vortex dynamics — a classical mathematics playground*, J. Math. Phys. 48,
065401 (2007).

### `PhyslibColdAtoms.PointVortex.velocity`

Velocity at displacement `r` from a point vortex of signed circulation `Γ`.
The physical law applies only away from the core. Lean takes division by zero to be zero.

```lean
def PhyslibColdAtoms.PointVortex.velocity (Γ : ℝ) (r : ℂ) : ℂ
```

Definition:

```lean
noncomputable def velocity (Γ : ℝ) (r : ℂ) : ℂ :=
  (Γ / (2 * Real.pi)) • (Complex.I / conj r)
```

### `PhyslibColdAtoms.PointVortex.inner_velocity`

The induced velocity is perpendicular to the displacement.

```lean
theorem PhyslibColdAtoms.PointVortex.inner_velocity (Γ : ℝ) {r : ℂ} (hr : r ≠ 0) :
  inner ℝ r (PhyslibColdAtoms.PointVortex.velocity Γ r) = 0
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibColdAtoms.PointVortex.norm_velocity`

The speed varies inversely with the distance to the vortex.

```lean
theorem PhyslibColdAtoms.PointVortex.norm_velocity (Γ : ℝ) (r : ℂ) :
  ‖PhyslibColdAtoms.PointVortex.velocity Γ r‖ = |Γ| / (2 * Real.pi * ‖r‖)
```

### `PhyslibColdAtoms.PointVortex.velocity_swap`

The two vortices of a dipole induce equal velocities at each other's positions.

```lean
theorem PhyslibColdAtoms.PointVortex.velocity_swap (Γ : ℝ) (x y : ℂ) :
  PhyslibColdAtoms.PointVortex.velocity (-Γ) (x - y) =
    PhyslibColdAtoms.PointVortex.velocity Γ (y - x)
```

### `PhyslibColdAtoms.PointVortex.IsDipole`

Two distinct trajectories in the plane with circulations `Γ` at `x` and `-Γ` at `y`,
each advected by the other vortex alone.

```lean
structure PhyslibColdAtoms.PointVortex.IsDipole (Γ : ℝ) (x y : ℝ → ℂ) : Prop
```

Definition:

```lean
structure IsDipole (Γ : ℝ) (x y : ℝ → ℂ) : Prop where
  /-- The cores never coincide. -/
  apart : ∀ t, x t ≠ y t
  /-- The second vortex carries the first. -/
  first : ∀ t, HasDerivAt x (velocity (-Γ) (x t - y t)) t
  /-- The first vortex carries the second. -/
  second : ∀ t, HasDerivAt y (velocity Γ (y t - x t)) t
```

### `PhyslibColdAtoms.PointVortex.translating_dipole`

Every distinct pair of starting points admits a translating solution for all real times.

```lean
theorem PhyslibColdAtoms.PointVortex.translating_dipole (Γ : ℝ) {a b : ℂ} (hab : a ≠ b) :
  PhyslibColdAtoms.PointVortex.IsDipole Γ
    (fun t => a + t • PhyslibColdAtoms.PointVortex.velocity Γ (b - a)) fun t =>
    b + t • PhyslibColdAtoms.PointVortex.velocity Γ (b - a)
```

Hypotheses:

- `hab : a ≠ b`

### `PhyslibColdAtoms.PointVortex.IsDipole.separation`

The whole separation vector of a dipole is constant, including its direction.

```lean
theorem PhyslibColdAtoms.PointVortex.IsDipole.separation {Γ : ℝ} {x y : ℝ → ℂ}
  (h : PhyslibColdAtoms.PointVortex.IsDipole Γ x y) (t : ℝ) : y t - x t = y 0 - x 0
```

Hypotheses:

- `h : PhyslibColdAtoms.PointVortex.IsDipole Γ x y`

### `PhyslibColdAtoms.PointVortex.IsDipole.translation`

Every dipole solving the equations follows the translating solution fixed by its initial
positions.

```lean
theorem PhyslibColdAtoms.PointVortex.IsDipole.translation {Γ : ℝ} {x y : ℝ → ℂ}
  (h : PhyslibColdAtoms.PointVortex.IsDipole Γ x y) (t : ℝ) :
  x t = x 0 + t • PhyslibColdAtoms.PointVortex.velocity Γ (y 0 - x 0) ∧
    y t = y 0 + t • PhyslibColdAtoms.PointVortex.velocity Γ (y 0 - x 0)
```

Hypotheses:

- `h : PhyslibColdAtoms.PointVortex.IsDipole Γ x y`
