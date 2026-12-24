# Bosons in one level as independent clusters

Module `PhyslibColdAtoms.BoseGas.Clusters`, source [`PhyslibColdAtoms/BoseGas/Clusters.lean`](../../../PhyslibColdAtoms/BoseGas/Clusters.lean).

## Overview

The atoms of an ideal Bose gas in one level can be drawn as **independent** clusters: the number of
clusters of `l` atoms is a Poisson number with the mean `qˡ/l`, `q = e^{-(E-μ)/k_BT}`. These are the
cycles of the permutations in Feynman's picture of the Bose gas. The bunching of bosons is then
carried by the atoms that share a cluster.

A number is described by its generating function `G(z)`, the mean of `zⁿ`: `e^{λ(z - 1)}` for a
Poisson number with mean `λ`, `e^{λ(zˡ - 1)}` for `l` times one, and products for sums of
independent numbers.

## Key results

* `hasProd_clusters` : all clusters together have the generating function `(1 - q)/(1 - qz)`.
* `hasSum_occupation` : this is that of the weights `(1 - q) qⁿ`, the Bose occupation.
* `hasSum_cluster_atoms`, `hasSum_cluster_partners` : the clusters hold `n̄ = q/(1 - q)` atoms in
  the mean, and `n̄²` ordered pairs of atoms sit in the same cluster. An atom has `n̄` partners.
* `hasSum_cluster_number`, `one_sub_inv_one_add` : there are `log(1 + n̄)` clusters in the mean.

### `PhyslibColdAtoms.clusterGen`

Generating function of the atoms in clusters of `l` atoms.

```lean
def PhyslibColdAtoms.clusterGen (q z : ℝ) (l : ℕ) : ℝ
```

Definition:

```lean
noncomputable def clusterGen (q z : ℝ) (l : ℕ) : ℝ := exp (q ^ l / l * (z ^ l - 1))
```

### `PhyslibColdAtoms.hasSum_log`

`∑ₗ qˡ/l = -log(1 - q)`, the sum from `l = 1`.

```lean
theorem PhyslibColdAtoms.hasSum_log {y : ℝ} (hy : |y| < 1) :
  HasSum (fun l => y ^ (l + 1) / ↑(l + 1)) (-Real.log (1 - y))
```

Hypotheses:

- `hy : |y| < 1`

### `PhyslibColdAtoms.hasProd_clusters`

**Independent clusters make the Bose occupation.**

```lean
theorem PhyslibColdAtoms.hasProd_clusters {q z : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hz : |z| ≤ 1) :
  HasProd (fun l => PhyslibColdAtoms.clusterGen q z (l + 1)) ((1 - q) / (1 - q * z))
```

Hypotheses:

- `hq0 : 0 ≤ q`
- `hq : q < 1`
- `hz : |z| ≤ 1`

### `PhyslibColdAtoms.hasSum_occupation`

Generating function of the weights `(1 - q) qⁿ`.

```lean
theorem PhyslibColdAtoms.hasSum_occupation {q z : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hz : |z| ≤ 1) :
  HasSum (fun n => (1 - q) * q ^ n * z ^ n) ((1 - q) / (1 - q * z))
```

Hypotheses:

- `hq0 : 0 ≤ q`
- `hq : q < 1`
- `hz : |z| ≤ 1`

### `PhyslibColdAtoms.hasSum_cluster_atoms`

**Atoms in clusters**: `∑ₗ l · qˡ/l = q/(1 - q)`.

```lean
theorem PhyslibColdAtoms.hasSum_cluster_atoms {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
  HasSum (fun l => ↑(l + 1) * (q ^ (l + 1) / ↑(l + 1))) (q / (1 - q))
```

Hypotheses:

- `hq0 : 0 ≤ q`
- `hq : q < 1`

### `PhyslibColdAtoms.hasSum_cluster_partners`

**Bunching**: the mean number of ordered pairs of atoms in the same cluster is the square of the
mean number of atoms, so an atom has as many partners as the level has atoms.

```lean
theorem PhyslibColdAtoms.hasSum_cluster_partners {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
  HasSum (fun l => ↑(l + 1) * (↑(l + 1) - 1) * (q ^ (l + 1) / ↑(l + 1))) ((q / (1 - q)) ^ 2)
```

Hypotheses:

- `hq0 : 0 ≤ q`
- `hq : q < 1`

### `PhyslibColdAtoms.one_sub_inv_one_add`

`1 - q = 1/(1 + n̄)` for `n̄ = q/(1 - q)`.

```lean
theorem PhyslibColdAtoms.one_sub_inv_one_add {q : ℝ} (hq : q < 1) : 1 - q = (1 + q / (1 - q))⁻¹
```

Hypotheses:

- `hq : q < 1`

### `PhyslibColdAtoms.hasSum_cluster_number`

**Number of clusters** in the mean: `log(1 + n̄)`.

```lean
theorem PhyslibColdAtoms.hasSum_cluster_number {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
  HasSum (fun l => q ^ (l + 1) / ↑(l + 1)) (Real.log (1 + q / (1 - q)))
```

Hypotheses:

- `hq0 : 0 ≤ q`
- `hq : q < 1`

### `PhyslibColdAtoms.cluster_atoms_bose`

For a level at `x = (E - μ)/k_BT` the mean number is the Bose occupation.

```lean
theorem PhyslibColdAtoms.cluster_atoms_bose (x : ℝ) :
  Real.exp (-x) / (1 - Real.exp (-x)) = PhyslibColdAtoms.bose x
```
