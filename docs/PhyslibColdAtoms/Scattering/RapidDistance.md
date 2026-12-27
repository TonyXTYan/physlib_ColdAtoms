# Radial distance from endpoint estimates on the shell band

Module `PhyslibColdAtoms.Scattering.RapidDistance`, source [`PhyslibColdAtoms/Scattering/RapidDistance.lean`](../../../PhyslibColdAtoms/Scattering/RapidDistance.lean).

## Overview

A fourth power of decay for the amplitude at each endpoint gives an
eighth power for the squared error. Integration over the radius removes
one power. The angular and Fourier factors together contribute a factor
of eight. The two endpoints have different phase gradients, so we keep
the two inverse powers separate until the last numerical estimate.

## Key results

* `shellDistance_endpoint` gives an inverse seventh power bound for the
  squared distance at times from 200 onwards, with a smaller coefficient
  from time 1000 onwards.

## Hypotheses

The sphere radius and kinetic coefficient are one. The input is the
radial shell with wave numbers from 1/8 to 3/8. The amplitude estimate at
both endpoints is required at every positive radius.

### `PhyslibColdAtoms.Scattering.shellDistance_endpoint`

A uniform estimate at both endpoints bounds the squared error by
a constant times the inverse seventh power of time. For times from 1000
onwards the fixed offsets cost a smaller fraction of each denominator.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_endpoint {t : ℝ} (ht : 200 ≤ t)
  (H :
    ∀ (r : ℝ),
      0 < r →
        ‖∫ (k : ℝ) in 1 / 8..3 / 8,
              PhyslibColdAtoms.Scattering.reversePhase (max 2 (1 + r)) t k *
                ↑(PhyslibColdAtoms.Scattering.beamBase k * Real.sin (k * min 1 r))‖ ≤
          384 / (t / 4 + r - 28) ^ 4 + 3456 / (3 * t / 4 + r - 18) ^ 4) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 1280000000000 / t ^ 7 ∧
    (1000 ≤ t → PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 8320000000 / t ^ 7)
```

Hypotheses:

- `ht : 200 ≤ t`
- `H : ∀ (r : ℝ), 0 < r → ‖∫ (k : ℝ) in 1 / 8..3 / 8, PhyslibColdAtoms.Scattering.reversePhase (max 2 (1 + r)) t k * ↑(PhyslibColdAtoms.Scattering.beamBase k * Real.sin (k * min 1 r))‖ ≤ 384 / (t / 4 + r - 28) ^ 4 + 3456 / (3 * t / 4 + r - 18) ^ 4`
