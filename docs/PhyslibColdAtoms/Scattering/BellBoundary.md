# Matched score tables for the count benchmark

Module `PhyslibColdAtoms.Scattering.BellBoundary`, source [`PhyslibColdAtoms/Scattering/BellBoundary.lean`](../../../PhyslibColdAtoms/Scattering/BellBoundary.lean).

## Overview

For each setting pair choose an unbiased binary outcome on each side,
with disagreement probability r. Give each diagonal pair probability
(1 − r)/2 and each off-diagonal pair r/2. There are no missed clicks.
The first two setting pairs have r = 0. At the remaining two use
2p(1 − d) and 2p(1 + d). Under uniform settings, this keeps the overall
disagreement probability p fixed while varying the sign bias d.

## Key results

* `BellLaw.boundaryLaw_local` places the zero-bias table on the local
  CHSH boundary.
* `BellLaw.boundaryLaw_chsh` and `BellLaw.boundaryLaw_fourth` identify
  the exact CHSH score and fourth correlation.
* `BellLaw.boundaryLaw_activity` and `BellLaw.boundaryLaw_signChance`
  give the two binomial parameters.
* `BellLaw.boundaryLaw_tight` attains equality in both score estimates.
* `BellLaw.boundaryLaw_excludes` applies a lower benchmark to events
  depending only on the two counts.

## Hypotheses

Assume 0 < p ≤ 1/4 and 0 ≤ d ≤ 1. These are abstract probability
tables with fair marginals. No physical implementation is assumed.
For the benchmark, use a fixed sample of independent records with
uniform settings. The conclusion does not extend to arbitrary tests
using the complete setting and outcome records.

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryRate`

Conditional disagreement probability for each setting pair.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.boundaryRate (p d : ℝ) (a b : Bool) : ℝ
```

Definition:

```lean
def boundaryRate (p d : ℝ) (a b : Bool) : ℝ :=
  if a then 2 * p * (if b then 1 + d else 1 - d) else 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw`

Abstract fair binary table with disagreement probability p and
conditional sign bias d, averaged over settings.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) : PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def boundaryLaw : BellLaw where
  cell a b := fairCell (boundaryRate p d a b)
  nonneg a b i j := by
    have h := boundaryRate_mem hp hd a b
    unfold fairCell
    split
    · exact le_rfl
    · split <;> linarith only [h.1, h.2]
  total a b := by
    norm_num [fairCell, Fintype.sum_option, Fin.sum_univ_two]
    ring
```

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_marginals`

Both marginals give probability one half to each port and zero to a miss.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_marginals {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) (a b : Bool) (i : PhyslibQuantumMechanics.Bell.Click) :
  (∑ j, (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).cell a b i j =
      if i = none then 0 else 1 / 2) ∧
    ∑ j, (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).cell a b j i =
      if i = none then 0 else 1 / 2
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_product`

With no missed clicks the correlation is one minus twice the disagreement rate.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_product {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) (a b : Bool) :
  PhyslibColdAtoms.Scattering.clickProduct
      ((PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).cell a b) =
    1 - 2 * PhyslibColdAtoms.Scattering.BellLaw.boundaryRate p d a b
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_fourth`

Fourth correlation of the matched table.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_fourth {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) :
  PhyslibColdAtoms.Scattering.clickProduct
      ((PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).cell true true) =
    1 - 4 * p * (1 + d)
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_chsh`

The signed CHSH score reaches two at d = 0 and rises by 8pd.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_chsh {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) :
  (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).chsh = 2 + 8 * p * d
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_local`

At zero bias the local score products factor through one common
hidden state. Alice's mean at her second setting is 1 − 4p.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_local {p : ℝ} (hp : p ∈ Set.Ioc 0 0.25) :
  (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp ⋯).IsLocal
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_nonlocal`

A positive bias takes the table strictly above the local bound.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_nonlocal {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) (h : 0 < d) :
  ¬(PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).IsLocal
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`
- `h : 0 < d`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_activity`

The common disagreement probability is p for every bias.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_activity {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) : (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).activity = p
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_signChance`

Among disagreements the probability of a positive change is (1 + d)/2.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_signChance {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) :
  (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).signChance = (1 + d) / 2
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_excludes`

If the abstract error sum at N exceeds twice the target, any
rejection set in the two counts at n ≤ N fails at least one error
target for these two particular tables.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_excludes {p d : ℝ} (hp : p ∈ Set.Ioc 0 0.25)
  (hd : d ∈ Set.Icc 0 1) {n N : ℕ} {α : ℝ} (hn : n ≤ N)
  (hb : 2 * α < PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk N p d) (A : Set (ℕ × ℕ)) :
  α <
      ((PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp ⋯).trials n).real
        {r |
          (PhyslibColdAtoms.Scattering.BellLaw.activeCount r,
              PhyslibColdAtoms.Scattering.BellLaw.plusCount r) ∈
            A} ∨
    α <
      ((PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).trials n).real
        {r |
            (PhyslibColdAtoms.Scattering.BellLaw.activeCount r,
                PhyslibColdAtoms.Scattering.BellLaw.plusCount r) ∈
              A}ᶜ
```

Hypotheses:

- `hp : p ∈ Set.Ioc 0 0.25`
- `hd : d ∈ Set.Icc 0 1`
- `hn : n ≤ N`
- `hb : 2 * α < PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk N p d`

### `PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_tight`

Substitution p = fv and d = z/(8v) saturates both score inequalities
of the sign test at u = f.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw_tight {f z v : ℝ} (hp : f * v ∈ Set.Ioc 0 0.25)
  (hd : z / (8 * v) ∈ Set.Icc 0 1) :
  (PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).chsh = 2 + z * f ∧
    PhyslibColdAtoms.Scattering.clickProduct
        ((PhyslibColdAtoms.Scattering.BellLaw.boundaryLaw hp hd).cell true true) =
      1 - 4 * (v + z / 8) * f
```

Hypotheses:

- `hp : f * v ∈ Set.Ioc 0 0.25`
- `hd : z / (8 * v) ∈ Set.Icc 0 1`
