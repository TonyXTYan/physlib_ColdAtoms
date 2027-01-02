# Curvature of the radial amplitude with a sine factor

Module `PhyslibColdAtoms.Scattering.SineCurvature`, source [`PhyslibColdAtoms/Scattering/SineCurvature.lean`](../../../PhyslibColdAtoms/Scattering/SineCurvature.lean).

## Overview

For `F(k) = b(k) sin(ky)`, squaring the second derivative gives products
of different derivatives of `b`. Subtracting the derivative of
`2y sin(ky) cos(ky) (b')² − 2y² sin²(ky) b b'` leaves a sum of squares.
The subtracted term integrates to zero because the slope of the shell
profile vanishes at both ends of the band.

## Key results

* `sine_curvature` bounds the integral of the squared second derivative
  by 84, uniformly for `0 ≤ y ≤ 1`.

## Hypotheses

The amplitude is `beamBase`, the reduced radial polynomial of the shell
beam, on the interval from one eighth to three eighths. The factor
`sin(ky)` uses the radius inside the unit sphere or the boundary value
`y = 1` for the exterior wave.

### `PhyslibColdAtoms.Scattering.sine_curvature`

The first two derivatives exist, the slope vanishes at both edges and the
squared curvature integrates to at most 84 throughout the unit sphere.

```lean
theorem PhyslibColdAtoms.Scattering.sine_curvature {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
  have F := fun k => PhyslibColdAtoms.Scattering.beamBase k * Real.sin (k * y);
  ∃ F' F'',
    (∀ (k : ℝ), HasDerivAt F (F' k) k) ∧
      (∀ (k : ℝ), HasDerivAt F' (F'' k) k) ∧
        Continuous F'' ∧ F' (1 / 8) = 0 ∧ F' (3 / 8) = 0 ∧ ∫ (k : ℝ) in 1 / 8..3 / 8, F'' k ^ 2 ≤ 84
```

Hypotheses:

- `hy : y ∈ Set.Icc 0 1`
