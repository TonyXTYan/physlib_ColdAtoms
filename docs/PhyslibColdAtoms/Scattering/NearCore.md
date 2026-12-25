# A partial wave is small near the core if the slopes are

Module `PhyslibColdAtoms.Scattering.NearCore`, source [`PhyslibColdAtoms/Scattering/NearCore.lean`](../../../PhyslibColdAtoms/Scattering/NearCore.lean).

## Overview

For a smooth function that is zero near the core, `|r ζ(r n)|² ≤ (r - κ) ∫ s² |∂ζ/∂s|² ds` along each direction `n`, by
the integral of the slope of `s ζ`. Summed over the directions, each partial wave at the distance `r` is at most
`4π (r - κ) ∫ |∇ζ|²` in the square. This holds without a core too.

## Key results

* `sq_ray_le` : along one direction.
* `sq_partOf_test_le` : **the bound for a partial wave**.

### `PhyslibColdAtoms.Scattering.sq_ray_le`

Along a ray, the wave times the distance is small near the core if its slope is.

```lean
theorem PhyslibColdAtoms.Scattering.sq_ray_le {z z' : ℝ → ℂ} {κ R : ℝ}
  (hz : ∀ (s : ℝ), HasDerivAt z (z' s) s) (hz' : Continuous z') (h0 : z κ = 0) (hR : z R = 0)
  {r : ℝ} (hr : r ∈ Set.Icc κ R) : ‖↑r * z r‖ ^ 2 ≤ (r - κ) * ∫ (s : ℝ) in κ..R, s ^ 2 * ‖z' s‖ ^ 2
```

Hypotheses:

- `hz : ∀ (s : ℝ), HasDerivAt z (z' s) s`
- `hz' : Continuous z'`
- `h0 : z κ = 0`
- `hR : z R = 0`
- `hr : r ∈ Set.Icc κ R`

### `PhyslibColdAtoms.Scattering.sq_along_le`

The slope along a direction is at most the whole slope.

```lean
theorem PhyslibColdAtoms.Scattering.sq_along_le (A : PhyslibColdAtoms.Scattering.Space3 →L[ℝ] ℂ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖A ↑n‖ ^ 2 ≤ ∑ i, ‖A (PhyslibColdAtoms.Scattering.axis i)‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.sq_partOf_test_le`

**A partial wave of a test function is small near the core**, by the mean square of the slopes.

```lean
theorem PhyslibColdAtoms.Scattering.sq_partOf_test_le {κ : ℝ} (hκ : 0 ≤ κ)
  (ζ : ↥(PhyslibColdAtoms.Scattering.testFunctions κ)) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ} (hr : κ < r) :
  ‖PhyslibColdAtoms.Scattering.partOf l m (↑ζ) r‖ ^ 2 ≤
    4 * Real.pi * ((r - κ) * PhyslibColdAtoms.Scattering.slopeSq ↑ζ)
```

Hypotheses:

- `hκ : 0 ≤ κ`
- `hr : κ < r`
