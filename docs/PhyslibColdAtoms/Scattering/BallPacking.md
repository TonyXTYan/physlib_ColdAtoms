# Disjoint copies of a transverse momentum region

Module `PhyslibColdAtoms.Scattering.BallPacking`, source [`PhyslibColdAtoms/Scattering/BallPacking.lean`](../../../PhyslibColdAtoms/Scattering/BallPacking.lean).

## Overview

Take all coordinate permutations and all sign choices for `(1, 2, 3)`.
Each vector has length `√14`. Two distinct vectors differ by at least one
in some coordinate. After rescaling to length `1/4` their separation is
therefore at least `1/(4√14)`, more than the diameter of the selected ball.
The reflection taking the original centre to each new one preserves volume
and the norm of every momentum.

## Key results

* `exists_transverse_packing` gives 48 disjoint images of the original ball.

## Hypotheses

The region is the open momentum ball of radius `1/32` centred on the first
axis at momentum `1/4`.

### `PhyslibColdAtoms.Scattering.exists_transverse_packing`

The transverse ball has at least 48 pairwise disjoint images under orthogonal
maps, all at the same distance from the origin.

```lean
theorem PhyslibColdAtoms.Scattering.exists_transverse_packing :
  ∃ T, Set.univ.PairwiseDisjoint fun i => ⇑(T i) '' PhyslibColdAtoms.Scattering.transverseRegion
```
