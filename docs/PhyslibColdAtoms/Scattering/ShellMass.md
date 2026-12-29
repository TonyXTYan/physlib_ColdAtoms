# The exact weight of the shell beam

Module `PhyslibColdAtoms.Scattering.ShellMass`, source [`PhyslibColdAtoms/Scattering/ShellMass.lean`](../../../PhyslibColdAtoms/Scattering/ShellMass.lean).

## Overview

In radial momentum coordinates the squared norm is the integral of
`4π k² (1 − (8k − 2)²)⁶` from `1/8` to `3/8`. With `x = 8k − 2` the limits are
`−1` and `1`. Integrating the derivative of `x (1 − x²)ⁿ` gives the moments
needed to evaluate this integral.

## Key results

* `shellBeam_packet_tight` and `shellBeam_on_band` describe the beam on its exact band.
* `shellInput_sq` gives the squared norm of the input before normalisation.
* `shellInput_sq_ge` gives a rational lower bound for estimates of relative error.

## Hypotheses

The beam is the radial momentum amplitude `shellBeam` in three dimensions.
The norm uses Lebesgue measure in momentum space.

### `PhyslibColdAtoms.Scattering.shellBeam_packet_tight`

The beam is supported on the closed band from one eighth to three eighths.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_packet_tight :
  PhyslibColdAtoms.Scattering.IsPacket (1 / 8) (3 / 8) PhyslibColdAtoms.Scattering.shellBeam
```

### `PhyslibColdAtoms.Scattering.shellBeam_on_band`

On the support of the beam the radial profile is a polynomial.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_on_band {k : ℝ} (hk : k ∈ Set.Icc (1 / 8) (3 / 8))
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.shellBeam (k • ↑n) = ↑((1 - (8 * k - 2) ^ 2) ^ 3)
```

Hypotheses:

- `hk : k ∈ Set.Icc (1 / 8) (3 / 8)`

### `PhyslibColdAtoms.Scattering.shell_radial_weight`

The radial part of the squared norm, before multiplying by the solid angle.

```lean
theorem PhyslibColdAtoms.Scattering.shell_radial_weight :
  ∫ (k : ℝ) in 1 / 8..3 / 8, k ^ 2 * (1 - (8 * k - 2) ^ 2) ^ 6 = 244 / 45045
```

### `PhyslibColdAtoms.Scattering.shellInput_sq`

The input norm includes the full solid angle and the radial Jacobian.

```lean
theorem PhyslibColdAtoms.Scattering.shellInput_sq :
  ‖PhyslibColdAtoms.Scattering.shellInput‖ ^ 2 = 4 * Real.pi * (244 / 45045)
```

### `PhyslibColdAtoms.Scattering.shellInput_sq_ge`

A rational lower bound on the weight for estimating relative errors.

```lean
theorem PhyslibColdAtoms.Scattering.shellInput_sq_ge :
  68 / 1000 ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖ ^ 2
```
