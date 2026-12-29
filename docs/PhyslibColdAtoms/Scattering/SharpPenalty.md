# Sharp bounds on the combined phase and flight penalties

Module `PhyslibColdAtoms.Scattering.SharpPenalty`, source [`PhyslibColdAtoms/Scattering/SharpPenalty.lean`](../../../PhyslibColdAtoms/Scattering/SharpPenalty.lean).

## Overview

Replacing the occupied share by one gives a lower bound on the root
flight error per unit share. If that error is small, a counterexample
can only occur in a short interval of phase widths. There a polynomial
inequality certifies each comparison using exact rational constants.

## Key results

* `StripDesign.sharp_penalty` uses the coefficients for the trial rate.
* `StripDesign.excess_penalty` uses those for the all-pair excess.

Both keep the negative quadratic correction to the root flight penalty.

## Hypotheses

The square root of the local flight cost is at most one. The comparison
concerns the specified analytic bound on the cost of finite flight and
preparation.

### `PhyslibColdAtoms.Scattering.StripDesign.sharp_penalty`

Lower bound on the combined penalty with the trial-rate coefficients.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sharp_penalty (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hy : √(PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share) ≤ 1) :
  have y := √(PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share);
  9281533500235e-14 * D.share < 2.16927377866280 * D.width + 15.26019072824279 * y - y ^ 2
```

Hypotheses:

- `hy : √(PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share) ≤ 1`

### `PhyslibColdAtoms.Scattering.StripDesign.excess_penalty`

Lower bound on the combined penalty with the all-pair excess coefficients.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.excess_penalty (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hy : √(PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share) ≤ 1) :
  have y := √(PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share);
  4581690340947e-14 * D.share < 1.01995678025458 * D.width + 8.10339968664318 * y - y ^ 2
```

Hypotheses:

- `hy : √(PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share) ≤ 1`
