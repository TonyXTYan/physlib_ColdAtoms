# Combined penalties for the inverse seventh power flight bound

Module `PhyslibColdAtoms.Scattering.RapidPenalty`, source [`PhyslibColdAtoms/Scattering/RapidPenalty.lean`](../../../PhyslibColdAtoms/Scattering/RapidPenalty.lean).

## Overview

The root flight error at full coverage scales as the inverse seven-halves
power of phase width. A constant preparation error adds to this term.
After shifting out that constant, squaring the comparison on a short
interval of possible widths gives a degree-sixteen polynomial. Exact
rational inequalities certify its sign there. The result extends to
partial coverage by concavity of the quadratic penalty.

## Key results

* `StripDesign.rapid_penalty` controls the trial-rate coefficients.
* `StripDesign.rapid_excess_penalty` controls the all-pair excess coefficients.

## Hypotheses

The error parameter is at most one and at least the cube of the occupied
share times the stated sum of the flight and preparation terms.

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_penalty`

Combined penalty for the trial-rate bound, including the quadratic
correction in the root error parameter.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_penalty (D : PhyslibColdAtoms.Scattering.StripDesign)
  {y : ℝ} (hy : y ≤ 1)
  (hz : D.share ^ 3 * (√(33280000000000 / (320000 * D.width) ^ 7) + √(2 / 10 ^ 10)) ≤ y) :
  698351435381e-14 * D.share ^ 3 < 1.48723805460214 * D.width + 13.01706806047770 * y - y ^ 2
```

Hypotheses:

- `hy : y ≤ 1`
- `hz : D.share ^ 3 * (√(33280000000000 / (320000 * D.width) ^ 7) + √(2 / 10 ^ 10)) ≤ y`

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_excess_penalty`

Combined penalty for the all-pair excess bound with its own coefficients.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_excess_penalty
  (D : PhyslibColdAtoms.Scattering.StripDesign) {y : ℝ} (hy : y ≤ 1)
  (hz : D.share ^ 3 * (√(33280000000000 / (320000 * D.width) ^ 7) + √(2 / 10 ^ 10)) ≤ y) :
  350848858407e-14 * D.share ^ 3 < 0.72733910828250 * D.width + 7.10981430037458 * y - y ^ 2
```

Hypotheses:

- `hy : y ≤ 1`
- `hz : D.share ^ 3 * (√(33280000000000 / (320000 * D.width) ^ 7) + √(2 / 10 ^ 10)) ≤ y`
