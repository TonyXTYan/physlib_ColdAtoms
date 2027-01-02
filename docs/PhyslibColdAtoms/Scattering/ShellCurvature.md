# The curvature of the radial shell profile

Module `PhyslibColdAtoms.Scattering.ShellCurvature`, source [`PhyslibColdAtoms/Scattering/ShellCurvature.lean`](../../../PhyslibColdAtoms/Scattering/ShellCurvature.lean).

## Overview

The reduced radial wave has momentum amplitude `b(k) = k (1 − (8k − 2)²)³`
on the shell. Both `b` and its first derivative vanish at the two endpoints.
The weighted integral of the squared amplitude and its first two derivatives
can be evaluated exactly. On changing variables to `x = 8k − 2` only the
even powers of `x` contribute.

## Key results

* `hasDerivAt_beamBase` and `hasDerivAt_beamSlope` give the derivatives on the band.
* `shell_curvature` bounds the weighted integral by 84.

## Hypotheses

The three polynomials agree with the reduced radial profile and its derivatives
on the band from one eighth to three eighths. The integral uses this band alone.

### `PhyslibColdAtoms.Scattering.beamBase`

Reduced radial amplitude on the band, including the factor of momentum.

```lean
def PhyslibColdAtoms.Scattering.beamBase (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def beamBase (k : ℝ) : ℝ := k * (1 - (8 * k - 2) ^ 2) ^ 3
```

### `PhyslibColdAtoms.Scattering.beamSlope`

First derivative of the reduced radial amplitude on the band.

```lean
def PhyslibColdAtoms.Scattering.beamSlope (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def beamSlope (k : ℝ) : ℝ :=
  (1 - (8 * k - 2) ^ 2) ^ 3 - 48 * k * (8 * k - 2) * (1 - (8 * k - 2) ^ 2) ^ 2
```

### `PhyslibColdAtoms.Scattering.beamCurve`

Second derivative of the reduced radial amplitude on the band.

```lean
def PhyslibColdAtoms.Scattering.beamCurve (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def beamCurve (k : ℝ) : ℝ :=
  -96 * (8 * k - 2) * (1 - (8 * k - 2) ^ 2) ^ 2 +
    384 * k * (1 - (8 * k - 2) ^ 2) * (5 * (8 * k - 2) ^ 2 - 1)
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_beamBase`

The slope differentiates the profile including its factor of momentum.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_beamBase (k : ℝ) :
  HasDerivAt PhyslibColdAtoms.Scattering.beamBase (PhyslibColdAtoms.Scattering.beamSlope k) k
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_beamSlope`

The derivative of the slope is the curvature polynomial.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_beamSlope (k : ℝ) :
  HasDerivAt PhyslibColdAtoms.Scattering.beamSlope (PhyslibColdAtoms.Scattering.beamCurve k) k
```

### `PhyslibColdAtoms.Scattering.continuous_beamCurve`

The curvature extends continuously to the ends of the band.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_beamCurve : Continuous PhyslibColdAtoms.Scattering.beamCurve
```

### `PhyslibColdAtoms.Scattering.beamBase_left`

There is no lower endpoint contribution from the amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.beamBase_left : PhyslibColdAtoms.Scattering.beamBase (1 / 8) = 0
```

### `PhyslibColdAtoms.Scattering.beamBase_right`

There is no upper endpoint contribution from the amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.beamBase_right : PhyslibColdAtoms.Scattering.beamBase (3 / 8) = 0
```

### `PhyslibColdAtoms.Scattering.beamSlope_left`

There is no lower endpoint contribution from the slope.

```lean
theorem PhyslibColdAtoms.Scattering.beamSlope_left : PhyslibColdAtoms.Scattering.beamSlope (1 / 8) = 0
```

### `PhyslibColdAtoms.Scattering.beamSlope_right`

There is no upper endpoint contribution from the slope.

```lean
theorem PhyslibColdAtoms.Scattering.beamSlope_right : PhyslibColdAtoms.Scattering.beamSlope (3 / 8) = 0
```

### `PhyslibColdAtoms.Scattering.shell_curvature_eq`

The exact weighted integral of the amplitude, slope and curvature.

```lean
theorem PhyslibColdAtoms.Scattering.shell_curvature_eq :
  ∫ (k : ℝ) in 1 / 8..3 / 8,
      k ^ 2 * PhyslibColdAtoms.Scattering.beamCurve k ^ 2 +
          (2 + 2 * k ^ 2) * PhyslibColdAtoms.Scattering.beamSlope k ^ 2 +
        k ^ 2 * PhyslibColdAtoms.Scattering.beamBase k ^ 2 =
    1019918539 / 12252240
```

### `PhyslibColdAtoms.Scattering.shell_curvature`

The weighted integral is less than 84.

```lean
theorem PhyslibColdAtoms.Scattering.shell_curvature :
  ∫ (k : ℝ) in 1 / 8..3 / 8,
      k ^ 2 * PhyslibColdAtoms.Scattering.beamCurve k ^ 2 +
          (2 + 2 * k ^ 2) * PhyslibColdAtoms.Scattering.beamSlope k ^ 2 +
        k ^ 2 * PhyslibColdAtoms.Scattering.beamBase k ^ 2 ≤
    84
```
