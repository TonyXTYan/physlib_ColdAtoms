# The partial waves of all axes leave nothing out

Module `PhyslibColdAtoms.Scattering.DirectionsComplete`, source [`PhyslibColdAtoms/Scattering/DirectionsComplete.lean`](../../../PhyslibColdAtoms/Scattering/DirectionsComplete.lean).

## Overview

A continuous function of the direction whose integrals with `P_l(n·m)` vanish for every angular
momentum `l` and every axis `m` is zero. By Rayleigh's expansion its integrals with the plane waves
`e^{in·v}` vanish too, and by the Stone-Weierstrass theorem these are enough to approximate any
continuous function on the sphere.

## Key results

* `integral_planeWave_eq_zero` : from the Legendre polynomials to the plane waves.
* `eq_zero_of_integral_legendre` : the function is zero.

### `PhyslibColdAtoms.Scattering.norm_direction`

```lean
theorem PhyslibColdAtoms.Scattering.norm_direction (n : ↑PhyslibColdAtoms.Scattering.Direction) : ‖↑n‖ = 1
```

### `PhyslibColdAtoms.Scattering.abs_inner_directions_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_inner_directions_le (n m : ↑PhyslibColdAtoms.Scattering.Direction) :
  |inner ℝ ↑n ↑m| ≤ 1
```

### `PhyslibColdAtoms.Scattering.integral_planeWave_eq_zero`

If all Legendre integrals vanish, so do the integrals with plane waves.

```lean
theorem PhyslibColdAtoms.Scattering.integral_planeWave_eq_zero
  {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hF : Continuous F)
  (h :
    ∀ (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          F n *
            ↑(PhyslibColdAtoms.Scattering.legendre l
                (inner ℝ ↑n ↑m)) ∂PhyslibColdAtoms.Scattering.solidAngle =
        0)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      F n * Complex.exp (Complex.I * ↑(inner ℝ (↑n) v)) ∂PhyslibColdAtoms.Scattering.solidAngle =
    0
```

Hypotheses:

- `hF : Continuous F`
- `h : ∀ (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction), ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), F n * ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑m)) ∂PhyslibColdAtoms.Scattering.solidAngle = 0`

### `PhyslibColdAtoms.Scattering.eq_zero_of_integral_legendre`

**The partial waves of all axes leave nothing out.**

```lean
theorem PhyslibColdAtoms.Scattering.eq_zero_of_integral_legendre
  {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hF : Continuous F)
  (h :
    ∀ (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          F n *
            ↑(PhyslibColdAtoms.Scattering.legendre l
                (inner ℝ ↑n ↑m)) ∂PhyslibColdAtoms.Scattering.solidAngle =
        0) :
  F = 0
```

Hypotheses:

- `hF : Continuous F`
- `h : ∀ (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction), ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), F n * ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑m)) ∂PhyslibColdAtoms.Scattering.solidAngle = 0`
