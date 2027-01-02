# Inverse-square sums over momentum transfers

Module `PhyslibColdAtoms.Scattering.TransferShells`, source [`PhyslibColdAtoms/Scattering/TransferShells.lean`](../../../PhyslibColdAtoms/Scattering/TransferShells.lean).

## Overview

In three dimensions the number of sites on the boundary of a cube of
integer radius m grows quadratically in m. Every such site has distance
at least hm from the origin on the lattice of spacing h. This bounds the
sum of inverse squared distances on each shell independently of its radius.

For a general finite set, sites outside the rounded cube have distance
greater than the cut-off. Bounding those terms by the inverse square of
the cut-off allows the estimate to depend only on the number of sites,
even if their distances are unbounded across a sequence of boxes.

## Key results

* `indexCube_shell_card` counts the sites added by increasing the radius by one.
* `sum_inv_sq_indexCube` bounds the sum for any integer radius.
* `sum_inv_sq_cutoffCube` allows for rounding a physical cut-off up to a site.
* `sum_inv_sq_le` allows any finite set, with extra sites outside the cube.
* `sum_inv_sq_volume_le` and `cutoffCube_volume_le` give bounds per unit volume.

## Hypotheses

The spacing h and physical cut-off Q are positive. At the origin the
summand is defined to be zero by Lean's convention for division by zero.
This gives the sum over all nonzero transfers, including the cube corners.
For a periodic box of positive side L, the spacing is 2π/L. The bound
on the sum per unit volume assumes a bound on the number of sites divided
by (LQ)³.

### `PhyslibColdAtoms.BoxSum.mem_cutoffCube_of_norm_le`

Every transfer of length at most Q belongs to the rounded cube,
including the origin.

```lean
theorem PhyslibColdAtoms.BoxSum.mem_cutoffCube_of_norm_le {h Q : ℝ} (hh : 0 < h) {n : Fin 3 → ℤ}
  (hn : ‖PhyslibColdAtoms.BoxSum.point h n‖ ≤ Q) : n ∈ PhyslibColdAtoms.BoxSum.cutoffCube h Q
```

Hypotheses:

- `hh : 0 < h`
- `hn : ‖PhyslibColdAtoms.BoxSum.point h n‖ ≤ Q`

### `PhyslibColdAtoms.BoxSum.indexCube`

The integer cube with each coordinate between −m and m inclusive.

```lean
def PhyslibColdAtoms.BoxSum.indexCube (m : ℕ) : Finset (Fin 3 → ℤ)
```

Definition:

```lean
def indexCube (m : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) (m : ℤ)
```

### `PhyslibColdAtoms.BoxSum.indexCube_shell_card`

**Number of sites on a cubical shell.** The shell at radius m + 1
contains the sites of the outer cube that are absent from the inner one.

```lean
theorem PhyslibColdAtoms.BoxSum.indexCube_shell_card (m : ℕ) :
  (PhyslibColdAtoms.BoxSum.indexCube (m + 1) \ PhyslibColdAtoms.BoxSum.indexCube m).card =
    24 * (m + 1) ^ 2 + 2
```

### `PhyslibColdAtoms.BoxSum.sum_inv_sq_indexCube_shell`

Each positive-radius shell contributes at most 26/h² because its
24(m + 1)² + 2 sites are all at least h(m + 1) from the origin.

```lean
theorem PhyslibColdAtoms.BoxSum.sum_inv_sq_indexCube_shell {h : ℝ} (hh : 0 < h) (m : ℕ) :
  ∑ n ∈ PhyslibColdAtoms.BoxSum.indexCube (m + 1) \ PhyslibColdAtoms.BoxSum.indexCube m,
      1 / ‖PhyslibColdAtoms.BoxSum.point h n‖ ^ 2 ≤
    26 / h ^ 2
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.sum_inv_sq_indexCube`

The sum of inverse squared transfer lengths grows at most linearly
with the integer radius. The origin contributes zero.

```lean
theorem PhyslibColdAtoms.BoxSum.sum_inv_sq_indexCube {h : ℝ} (hh : 0 < h) (m : ℕ) :
  ∑ n ∈ PhyslibColdAtoms.BoxSum.indexCube m, 1 / ‖PhyslibColdAtoms.BoxSum.point h n‖ ^ 2 ≤
    26 * ↑m / h ^ 2
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.sum_inv_sq_cutoffCube`

**Inverse-square bound at a physical cut-off.** A rounded cube
contains at most Q/h + 1 shells, each contributing at most 26/h².

```lean
theorem PhyslibColdAtoms.BoxSum.sum_inv_sq_cutoffCube {h Q : ℝ} (hh : 0 < h) (hQ : 0 < Q) :
  ∑ n ∈ PhyslibColdAtoms.BoxSum.cutoffCube h Q, 1 / ‖PhyslibColdAtoms.BoxSum.point h n‖ ^ 2 ≤
    26 * (Q + h) / h ^ 3
```

Hypotheses:

- `hh : 0 < h`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.BoxSum.sum_inv_sq_le`

**Any finite transfer set.** Inside the rounded cube the shell bound
applies. Each site outside contributes at most 1/Q².

```lean
theorem PhyslibColdAtoms.BoxSum.sum_inv_sq_le {h Q : ℝ} (hh : 0 < h) (hQ : 0 < Q) (S : Finset (Fin 3 → ℤ)) :
  ∑ n ∈ S, 1 / ‖PhyslibColdAtoms.BoxSum.point h n‖ ^ 2 ≤ 26 * (Q + h) / h ^ 3 + ↑S.card / Q ^ 2
```

Hypotheses:

- `hh : 0 < h`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.BoxSum.sum_inv_sq_volume_le`

**Inverse-square sum per unit volume.** For a bound D on the
number of transfer labels per (LQ)³, the sum divided by the box volume
grows at most linearly in Q at fixed L.

```lean
theorem PhyslibColdAtoms.BoxSum.sum_inv_sq_volume_le {L Q D : ℝ} (hL : 0 < L) (hQ : 0 < Q)
  {S : Finset (Fin 3 → ℤ)} (hD : ↑S.card / (L * Q) ^ 3 ≤ D) :
  (∑ n ∈ S, 1 / ‖PhyslibColdAtoms.BoxSum.point (2 * Real.pi / L) n‖ ^ 2) / L ^ 3 ≤
    Q * (26 * (1 + 2 * Real.pi / (L * Q)) / (2 * Real.pi) ^ 3 + D)
```

Hypotheses:

- `hL : 0 < L`
- `hQ : 0 < Q`
- `hD : ↑S.card / (L * Q) ^ 3 ≤ D`

### `PhyslibColdAtoms.BoxSum.cutoffCube_volume_le`

The number of sites in the rounded cube per unit volume, allowing
an extra three sites in each coordinate for rounding and the origin.

```lean
theorem PhyslibColdAtoms.BoxSum.cutoffCube_volume_le {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
  ↑(PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) R).card / L ^ 3 ≤ (R / Real.pi + 3 / L) ^ 3
```

Hypotheses:

- `hL : 0 < L`
- `hR : 0 < R`
