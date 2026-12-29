# Counting momentum transfers in a cube

Module `PhyslibColdAtoms.Scattering.TransferCount`, source [`PhyslibColdAtoms/Scattering/TransferCount.lean`](../../../PhyslibColdAtoms/Scattering/TransferCount.lean).

## Overview

In a periodic box of side L the reciprocal spacing is h = 2π/L. To retain
every transfer through wave number Q one can keep all indices with each
coordinate between −⌈Q/h⌉ and ⌈Q/h⌉. This includes the incident mode,
even though its term in the outgoing rate is zero.

The number of sites is close to (LQ/π)³. A bound on the rounding error
works whether the box grows, the cut-off grows or both grow together.

## Key results

* `cutoffCube_card` counts all sites, including the central one.
* `cutoffCube_density_bounds` bounds the count divided by (LQ)³.
* `tendsto_cutoffCube_density` gives the limiting value 1/π³.

## Hypotheses

The density bounds use positive L and Q. For the limit their product tends
to infinity. The count is for the full cube of indices, including its corners.

### `PhyslibColdAtoms.BoxSum.zero_mem_cutoffCube`

The origin is one of the sites in the cube.

```lean
theorem PhyslibColdAtoms.BoxSum.zero_mem_cutoffCube (h Q : ℝ) : 0 ∈ PhyslibColdAtoms.BoxSum.cutoffCube h Q
```

### `PhyslibColdAtoms.BoxSum.cutoffCube_card`

The cube contains 2⌈Q/h⌉ + 1 sites in each direction.

```lean
theorem PhyslibColdAtoms.BoxSum.cutoffCube_card (h Q : ℝ) :
  (PhyslibColdAtoms.BoxSum.cutoffCube h Q).card = (2 * ⌈Q / h⌉₊ + 1) ^ 3
```

### `PhyslibColdAtoms.BoxSum.cutoffCube_density_bounds`

**Boundary correction.** Rounding up both endpoints and counting the
central site adds at most three to the length LQ/π in each direction.

```lean
theorem PhyslibColdAtoms.BoxSum.cutoffCube_density_bounds {L Q : ℝ} (hL : 0 < L) (hQ : 0 < Q) :
  (1 / Real.pi) ^ 3 ≤ ↑(PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q).card / (L * Q) ^ 3 ∧
    ↑(PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q).card / (L * Q) ^ 3 ≤
      (1 / Real.pi + 3 / (L * Q)) ^ 3
```

Hypotheses:

- `hL : 0 < L`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.BoxSum.tendsto_cutoffCube_density`

**Density of sites in a growing cube.** Only the product LQ needs to
diverge. The two scales need no prescribed relative growth.

```lean
theorem PhyslibColdAtoms.BoxSum.tendsto_cutoffCube_density {L Q : ℕ → ℝ}
  (hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < Q n)
  (h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop) :
  Filter.Tendsto
    (fun n =>
      ↑(PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n)).card / (L n * Q n) ^ 3)
    Filter.atTop (nhds ((1 / Real.pi) ^ 3))
```

Hypotheses:

- `hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < Q n`
- `h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop`
