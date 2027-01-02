# The squared flight error decays as the inverse seventh power

Module `PhyslibColdAtoms.Scattering.RapidSettling`, source [`PhyslibColdAtoms/Scattering/RapidSettling.lean`](../../../PhyslibColdAtoms/Scattering/RapidSettling.lean).

## Overview

The shell profile vanishes cubically at each end of its band.
Shifting the integral into the lower half-plane makes the dependence
on these two zeros explicit. Each vertical side contributes a third
moment of a decaying exponential. This gives four inverse powers of
the phase gradient for the amplitude. Squaring and integrating over
the radius leaves seven inverse powers of flight time.

## Key results

* `shell_remainder_bound` controls the oscillatory integral at every
  positive radius from time 200.
* `shellDistance_seventh` bounds the squared error at any positive time.
* `shellDistance_seventh_late` improves the coefficient to 8.32 × 10⁹
  from time 1000. At that time the squared error is at most 8.32 × 10⁻¹².

## Hypotheses

The nominal spherically symmetric shell has wave numbers from 1/8 to
3/8 and the specified cubic profile. Both masses and the hard-sphere
radius are one, with ℏ = 1. An arbitrary perturbation of the initial
state requires an additional preparation allowance.

### `PhyslibColdAtoms.Scattering.shell_remainder_bound`

Each end of the band contributes an inverse fourth power.

```lean
theorem PhyslibColdAtoms.Scattering.shell_remainder_bound {t : ℝ} (ht : 200 ≤ t) (r : ℝ) (hr : 0 < r) :
  ‖∫ (k : ℝ) in 1 / 8..3 / 8,
        PhyslibColdAtoms.Scattering.reversePhase (max 2 (1 + r)) t k *
          ↑(PhyslibColdAtoms.Scattering.beamBase k * Real.sin (k * min 1 r))‖ ≤
    384 / (t / 4 + r - 28) ^ 4 + 3456 / (3 * t / 4 + r - 18) ^ 4
```

Hypotheses:

- `ht : 200 ≤ t`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.shellDistance_seventh`

Across all positive times, splice the two-endpoint estimate to the
inverse-cubic estimate at time 200.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_seventh {t : ℝ} (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 1280000000000 / t ^ 7
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.shellDistance_seventh_late`

The smaller coefficient uses both endpoint gradients at times
from 1000 onwards.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_seventh_late {t : ℝ} (ht : 1000 ≤ t) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 8320000000 / t ^ 7
```

Hypotheses:

- `ht : 1000 ≤ t`
