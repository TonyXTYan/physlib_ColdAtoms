# Shifting a finite band into the lower half-plane

Module `PhyslibColdAtoms.Scattering.ContourShift`, source [`PhyslibColdAtoms/Scattering/ContourShift.lean`](../../../PhyslibColdAtoms/Scattering/ContourShift.lean).

## Overview

Close the band by a rectangle of depth T. The integral along its lower
edge tends to zero. The two vertical integrals are bounded by third
moments of exponential tails. Cubic vanishing at the band edges thus
gives inverse fourth powers of the respective decay rates.

## Key results

* `band_contour_le` bounds the norm of the integral along the original
  real band by the sum of the two edge contributions.

## Hypotheses

The integrand is entire. On each downward vertical edge it is bounded
by a nonnegative multiple of a cubic times a decaying exponential.
Across the band it decays uniformly at least as fast as exp(−T).

### `PhyslibColdAtoms.Scattering.band_contour_le`

Shift the real interval downwards. Only the two endpoints contribute
to the bound after the lower edge tends to zero.

```lean
theorem PhyslibColdAtoms.Scattering.band_contour_le {F : ℂ → ℂ} (hf : Differentiable ℂ F) {a b A B p q : ℝ}
  (hab : a ≤ b) (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 < p) (hq : 0 < q)
  (hl : ∀ (y : ℝ), 0 ≤ y → ‖F (↑a - ↑y * Complex.I)‖ ≤ A * y ^ 3 * Real.exp (-p * y))
  (hr : ∀ (y : ℝ), 0 ≤ y → ‖F (↑b - ↑y * Complex.I)‖ ≤ B * y ^ 3 * Real.exp (-q * y))
  (hd : ∀ x ∈ Set.Icc a b, ∀ (y : ℝ), 0 ≤ y → ‖F (↑x - ↑y * Complex.I)‖ ≤ Real.exp (-y)) :
  ‖∫ (x : ℝ) in a..b, F ↑x‖ ≤ 6 * A / p ^ 4 + 6 * B / q ^ 4
```

Hypotheses:

- `hf : Differentiable ℂ F`
- `hab : a ≤ b`
- `ha : 0 ≤ A`
- `hb : 0 ≤ B`
- `hp : 0 < p`
- `hq : 0 < q`
- `hl : ∀ (y : ℝ), 0 ≤ y → ‖F (↑a - ↑y * Complex.I)‖ ≤ A * y ^ 3 * Real.exp (-p * y)`
- `hr : ∀ (y : ℝ), 0 ≤ y → ‖F (↑b - ↑y * Complex.I)‖ ≤ B * y ^ 3 * Real.exp (-q * y)`
- `hd : ∀ x ∈ Set.Icc a b, ∀ (y : ℝ), 0 ≤ y → ‖F (↑x - ↑y * Complex.I)‖ ≤ Real.exp (-y)`
