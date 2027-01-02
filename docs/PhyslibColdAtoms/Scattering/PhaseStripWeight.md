# Post-collision weight and mismatch across 901 phase strips

Module `PhyslibColdAtoms.Scattering.PhaseStripWeight`, source [`PhyslibColdAtoms/Scattering/PhaseStripWeight.lean`](../../../PhyslibColdAtoms/Scattering/PhaseStripWeight.lean).

## Overview

Each first input lies on a strip with its own integer turn of the free
phase. Removing that turn leaves at most 0.01 radians. The radial change
also affects the shell profile and the hard-sphere phase. A uniform
bound on the difference of reference amplitudes and a single global
squared error estimate control the actual finite-time packet.

## Key results

* `phaseWindow_reference` bounds the complex amplitude difference on
  every strip for the outgoing reference.
* `phaseWindow_pair` bounds both the admitted weight and the integrated
  squared amplitude mismatch for the measured packet.
* `phaseWindow_admission` gives the admitted fraction before detection,
  with the full packet weight in the denominator.

## Hypotheses

The hard sphere has radius one. The free kinetic coefficient is one
and the flight time is fixed at 10⁹. The input may differ from the
correlated shell by 10⁻⁹ in absolute L² norm without any symmetry
requirement on that error. For opposite local windows the total
momentum is zero. An admitted fraction alone gives no detector score.

### `PhyslibColdAtoms.Scattering.phaseWindow_reference`

Each turn gives the same reference bound, including the change of
scattering phase and the variation in the shell profile.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_reference {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow) :
  ‖PhyslibColdAtoms.Scattering.shellReference 1000000000 k -
        PhyslibColdAtoms.Scattering.shellReference 1000000000
          (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤
    101e-4
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.phaseWindow`

### `PhyslibColdAtoms.Scattering.phaseWindow_pair`

The two post-collision input weights sum to at least 1.93 × 10⁻¹¹.
The integrated squared mismatch is at most one ten-thousandth of this
combined weight. Both quantities are unnormalised.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_pair {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  193 / 10 ^ 13 ≤
      PhyslibColdAtoms.Scattering.pairedWeight PhyslibColdAtoms.Scattering.phaseWindow x ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.phaseWindow,
          PhyslibColdAtoms.Scattering.kickDefect x k ≤
        1e-4 * PhyslibColdAtoms.Scattering.pairedWeight PhyslibColdAtoms.Scattering.phaseWindow x ∧
      ‖x‖ ^ 2 ≤ 7e-2
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.phaseWindow_admission`

A strictly positive full weight and a lower bound on the probability
of admission by the two windows, with every incident pair counted.

```lean
theorem PhyslibColdAtoms.Scattering.phaseWindow_admission {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  0 < ‖x‖ ^ 2 ∧
    275 / 10 ^ 12 <
        PhyslibColdAtoms.Scattering.pairedWeight PhyslibColdAtoms.Scattering.phaseWindow x /
          ‖x‖ ^ 2 ∧
      PhyslibColdAtoms.Scattering.pairedWeight PhyslibColdAtoms.Scattering.phaseWindow x / ‖x‖ ^ 2 ≤
        1
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
