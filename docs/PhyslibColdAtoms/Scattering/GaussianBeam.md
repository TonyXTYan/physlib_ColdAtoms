# A Gaussian beam summed over all directions

Module `PhyslibColdAtoms.Scattering.GaussianBeam`, source [`PhyslibColdAtoms/Scattering/GaussianBeam.lean`](../../../PhyslibColdAtoms/Scattering/GaussianBeam.lean).

## Overview

A Gaussian beam `e^{-s²|K - K₀|²}` with wave number `k = |K₀|` has the weight `e^{-(sk)²|e - n₀|²}` in the
direction `e`, on the sphere `|K| = k`. This file sums it over all directions.

## Key results

* `integral_exp_inner` : `a ∫ e^{a e·m} dΩ(e) = 4π sinh a`.
* `integral_exp_beam` : `∫ e^{-x²|e - m|²} dΩ(e) = π(1 - e^{-4x²})/x²`.

## Proof

Turning the frame changes no integral over the directions, so its slope at the start is zero. For `y e^{ax}` with
two components `x`, `y` of the direction this gives `∫ x e^{ax} = a ∫ y² e^{ax}`, and with `x² + y² + z² = 1` an
equation for `J(a) = ∫ e^{ax}`: `(aJ)'' = aJ`.

### `PhyslibColdAtoms.Scattering.integral_exp_inner`

**An exponential over all directions**: `a ∫ e^{a e·m} dΩ(e) = 4π sinh a`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_exp_inner (a : ℝ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  a *
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        Real.exp (a * inner ℝ ↑e ↑m) ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi * Real.sinh a
```

### `PhyslibColdAtoms.Scattering.integral_exp_beam`

**A Gaussian beam over all directions**: `∫ e^{-x²|e - m|²} dΩ(e) = π(1 - e^{-4x²})/x²`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_exp_beam {x : ℝ} (hx : x ≠ 0)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      Real.exp (-(x ^ 2 * ‖↑e - ↑m‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle =
    Real.pi * (1 - Real.exp (-(4 * x ^ 2))) / x ^ 2
```

Hypotheses:

- `hx : x ≠ 0`
