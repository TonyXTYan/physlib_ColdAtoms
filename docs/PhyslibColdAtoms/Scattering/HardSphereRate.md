# A numerical settling rate for the unit hard sphere

Module `PhyslibColdAtoms.Scattering.HardSphereRate`, source [`PhyslibColdAtoms/Scattering/HardSphereRate.lean`](../../../PhyslibColdAtoms/Scattering/HardSphereRate.lean).

## Overview

Outside a hard sphere the potential vanishes. The comparison wave is cut off near the core
to meet the boundary condition. For wave numbers from `1/8` to `1/2` we evaluate the bound for this
error and the source it creates. The result bounds the L² error of the measured momenta
by `10⁷ M / t`, where `M` bounds the final amplitude and its first two radial derivatives.

## Key results

* `unitSphere_settlingRate_bound` isolates the contribution of the cut between radii 2 and 3.
* `unitSphere_settlingRate_le` bounds the coefficient of `M / t` by `10⁷`.

## Hypotheses

The core radius and the coefficient of the kinetic energy are both one. The potential
outside the core is zero. This conservative estimate gives a sufficient waiting time.

### `PhyslibColdAtoms.Scattering.unitSphere_settlingRate_bound`

The contribution from the core is linear in the bound on the cut, with no additional
term from the potential outside. The term 6 covers the volume of the momentum shell.

```lean
theorem PhyslibColdAtoms.Scattering.unitSphere_settlingRate_bound :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange
          (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).settlingRate
      2 0 1 (1 / 8) (1 / 2) ≤
    125 * PhyslibColdAtoms.Scattering.coreCutBound ⋯ ⋯ + 6
```

### `PhyslibColdAtoms.Scattering.unitSphere_settlingRate_le`

The unit hard sphere has a settling coefficient at most `10⁷` on this band.

```lean
theorem PhyslibColdAtoms.Scattering.unitSphere_settlingRate_le :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange
          (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).settlingRate
      2 0 1 (1 / 8) (1 / 2) ≤
    10000000
```
