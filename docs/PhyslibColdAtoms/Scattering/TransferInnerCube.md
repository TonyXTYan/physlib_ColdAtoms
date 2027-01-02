# A lower bound on the number of retained momentum transfers

Module `PhyslibColdAtoms.Scattering.TransferInnerCube`, source [`PhyslibColdAtoms/Scattering/TransferInnerCube.lean`](../../../PhyslibColdAtoms/Scattering/TransferInnerCube.lean).

## Overview

A set that covers every nonzero transfer through Q must contain the nonzero
sites of a smaller cube. With lattice spacing h ≤ Q/4, rounding the half-width
Q/4 up to the next lattice point costs at most h in each coordinate. Even
the corners then have length at most Q.

For a periodic box of side L this gives a lower bound proportional to (LQ)³
on the number of retained sites, counting the origin once. Removing another
cube of fixed half-width R leaves a lower bound on the number of sites far
from the origin. Each of those sites has length greater than R.

## Key results

* `norm_point_le_of_mem_innerCube` bounds the length of each transfer in the
  smaller cube.
* `innerCube_subset_of_covers` places the smaller cube inside any covering
  set with the origin added.
* `density_lower_of_covers` bounds the count divided by (LQ)³ from below.
* `innerCube_sdiff_volume_lower` counts the remaining sites per unit volume
  after removing a cube through R.

## Hypotheses

All lengths and the lattice spacing are positive. The inclusion in the
covered ball uses h ≤ Q/4. For the count per unit volume use h = 2π/L.
The difference estimate needs no ordering between Q and R.

### `PhyslibColdAtoms.BoxSum.norm_point_le_of_mem_innerCube`

Every point of the rounded cube through Q/4 lies in the closed ball of
radius Q when the lattice spacing is at most Q/4.

```lean
theorem PhyslibColdAtoms.BoxSum.norm_point_le_of_mem_innerCube {h Q : ℝ} (hh : 0 < h) (hmesh : h ≤ Q / 4)
  {n : Fin 3 → ℤ} (hn : n ∈ PhyslibColdAtoms.BoxSum.cutoffCube h (Q / 4)) :
  ‖PhyslibColdAtoms.BoxSum.point h n‖ ≤ Q
```

Hypotheses:

- `hh : 0 < h`
- `hmesh : h ≤ Q / 4`
- `hn : n ∈ PhyslibColdAtoms.BoxSum.cutoffCube h (Q / 4)`

### `PhyslibColdAtoms.BoxSum.innerCube_subset_of_covers`

**Transfers forced by coverage.** Adding the origin once accounts for
the one point that the coverage condition may omit.

```lean
theorem PhyslibColdAtoms.BoxSum.innerCube_subset_of_covers {h Q : ℝ} {S : Finset (Fin 3 → ℤ)} (hh : 0 < h)
  (hmesh : h ≤ Q / 4) (hS : PhyslibColdAtoms.BoxSum.Covers h Q S) :
  PhyslibColdAtoms.BoxSum.cutoffCube h (Q / 4) ⊆ insert 0 S
```

Hypotheses:

- `hh : 0 < h`
- `hmesh : h ≤ Q / 4`
- `hS : PhyslibColdAtoms.BoxSum.Covers h Q S`

### `PhyslibColdAtoms.BoxSum.density_lower_of_covers`

**Lower density of any covering set.** Count the incident site once,
including when the set already contains it.

```lean
theorem PhyslibColdAtoms.BoxSum.density_lower_of_covers {L Q : ℝ} {S : Finset (Fin 3 → ℤ)} (hL : 0 < L)
  (hQ : 0 < Q) (hh : 2 * Real.pi / L ≤ Q / 4)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) :
  (1 / (4 * Real.pi)) ^ 3 ≤ ↑(insert 0 S).card / (L * Q) ^ 3
```

Hypotheses:

- `hL : 0 < L`
- `hQ : 0 < Q`
- `hh : 2 * Real.pi / L ≤ Q / 4`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`

### `PhyslibColdAtoms.BoxSum.innerCube_sdiff_volume_lower`

Lower bound per unit volume on the sites of the inner cube that lie
outside the rounded cube through R. The bound may be negative for large R.

```lean
theorem PhyslibColdAtoms.BoxSum.innerCube_sdiff_volume_lower {L Q R : ℝ} (hL : 0 < L) (hQ : 0 < Q)
  (hR : 0 < R) :
  (1 / (4 * Real.pi)) ^ 3 * Q ^ 3 - (R / Real.pi + 3 / L) ^ 3 ≤
    ↑(PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) (Q / 4) \
            PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) R).card /
      L ^ 3
```

Hypotheses:

- `hL : 0 < L`
- `hQ : 0 < Q`
- `hR : 0 < R`
