# The shell beam settles by time 88

Module `PhyslibColdAtoms.Scattering.RadialSettling`, source [`PhyslibColdAtoms/Scattering/RadialSettling.lean`](../../../PhyslibColdAtoms/Scattering/RadialSettling.lean).

## Overview

Inside a unit hard sphere only the freely propagated final packet contributes
to the error. Outside it the outgoing parts cancel and only an incoming
oscillatory integral remains. In both regions two integrations by parts give
a squared error controlled by the packet curvature and an inverse fourth
power of the phase gradient. Integrating over the radius yields a bound
that decays as `1/t³` for the squared distance.

## Key results

* `shellDistance_sq_le` gives a rational function of time bounding the squared
  distance between the actual and asymptotic momentum amplitudes.
* `shellDistance_sq_after` gives a single bound for all times after a chosen
  positive time.
* `shellBeam_settled_by_88` proves a relative L² error of at most `1/8` from
  time 88 onwards.

## Hypotheses

The incident relative momentum amplitude is `shellBeam`. It is radial, with
wave numbers from `1/8` to `3/8`. The radius of the sphere and the coefficient
of the kinetic energy are one. We remove the free phase before comparison.
This gives a sufficient time with the time origin fixed by the incident packet.

### `PhyslibColdAtoms.Scattering.shellDistance_phaseWeight`

The time dependence is entirely in the integrated phase weight.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_phaseWeight {t : ℝ} (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤
    672 * ∫ (r : ℝ) in Set.Ioi 0, PhyslibColdAtoms.Scattering.phaseWeight (1 + r) t
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.shellDistance_sq_after`

Bound all later errors without assuming that the actual error is monotone.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_sq_after {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
  PhyslibColdAtoms.Scattering.shellDistance u ^ 2 ≤
    56 / t * (1 / (1 + t / 4) ^ 2 - 1 / (1 + 3 * t / 4) ^ 2)
```

Hypotheses:

- `ht : 0 < t`
- `hu : t ≤ u`

### `PhyslibColdAtoms.Scattering.shellDistance_sq_le`

At every positive time the squared absolute error has this explicit upper bound.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_sq_le {t : ℝ} (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤
    56 / t * (1 / (1 + t / 4) ^ 2 - 1 / (1 + 3 * t / 4) ^ 2)
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.shellDistance_sq_at_88`

A bound on the absolute error used for measurements on a part of momentum space.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_sq_at_88 {t : ℝ} (ht : 88 ≤ t) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 2520 / 2374681
```

Hypotheses:

- `ht : 88 ≤ t`

### `PhyslibColdAtoms.Scattering.shellBeam_settled_by_88`

From time 88 onwards the relative error in the momentum state is at most an eighth.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_settled_by_88 {t : ℝ} (ht : 88 ≤ t) :
  PhyslibColdAtoms.Scattering.shellDistance t ≤ ‖PhyslibColdAtoms.Scattering.shellInput‖ / 8
```

Hypotheses:

- `ht : 88 ≤ t`
