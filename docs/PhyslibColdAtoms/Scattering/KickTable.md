# Nine recorded outcomes for a pair of Bragg observations

Module `PhyslibColdAtoms.Scattering.KickTable`, source [`PhyslibColdAtoms/Scattering/KickTable.lean`](../../../PhyslibColdAtoms/Scattering/KickTable.lean).

## Overview

Each station accepts a union of two windows before the settings are chosen.
The two filters agree at zero total momentum. Inside the windows, the
offset labels orthogonal momentum ladders. Integrate the nine weights,
adding the complement to the double miss, then divide by the weight of
the entire packet. This needs no lower bound on the admitted fraction.

## Key results

* `KickSelection.table_law` proves positivity and normalisation.
* `KickSelection.table_left` and `KickSelection.table_right` prove that neither
  station's recorded marginal depends on the other pulse.
* `KickSelection.clickProduct_table` gives the correlation including misses.

## Hypotheses

A trial starts with one distinguishable pair of nonzero total weight.
The local filters retain coherence, and the independent detectors
work with probability 17/20. A miss and any rung other than one
score +1. A detection on rung one scores −1.

### `PhyslibColdAtoms.Scattering.KickSelection.outside`

Weight outside the union of both incident momentum windows.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.outside (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def outside (x : SquareIntegrable) : ℝ := ∫ k in (pairedRegion S.labels)ᶜ, ‖x k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.KickSelection.outside_nonneg`

Outside events have nonnegative weight.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.outside_nonneg
  (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : 0 ≤ S.outside x
```

### `PhyslibColdAtoms.Scattering.KickSelection.weight_add_outside`

The incident mass splits into admitted and rejected pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.weight_add_outside
  (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.pairedWeight S.labels x + S.outside x = ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.KickSelection.table`

Joint probabilities on all incident pairs. A rejection at both
stations contributes to the double miss.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.table (S : PhyslibColdAtoms.Scattering.KickSelection)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (i j : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
def table (i j : Click) : ℝ :=
  ((∫ k in S.labels, S.counts a b x k i j) +
    (if i = none ∧ j = none then S.outside x else 0)) / ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.KickSelection.table_law`

Probabilities are nonnegative and sum to one even when the
admission probability is zero.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.table_law (S : PhyslibColdAtoms.Scattering.KickSelection)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (hx : 0 < ‖x‖ ^ 2) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ S.table a b x i j) ∧
    ∑ i, ∑ j, S.table a b x i j = 1
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.table_left`

The distribution of the first record is independent of the second pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.table_left (S : PhyslibColdAtoms.Scattering.KickSelection)
  {α β β' : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (b' : PhyslibColdAtoms.Scattering.KickSetting β') (i : PhyslibQuantumMechanics.Bell.Click) :
  ∑ j, S.table a b x i j = ∑ j, S.table a b' x i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.table_right`

The distribution of the second record is independent of the first pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.table_right
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β α' : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a' : PhyslibColdAtoms.Scattering.KickSetting α') (j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ i, S.table a b x i j = ∑ i, S.table a' b x i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.corr`

Unnormalised signed product at a given momentum label.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.corr (S : PhyslibColdAtoms.Scattering.KickSelection)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def corr (k : Space3) : ℝ := clickProduct (S.counts a b x k)
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_corr`

The signed product is integrable over the admitted labels.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_corr
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.IntegrableOn (S.corr a b x) S.labels MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.KickSelection.clickProduct_table`

Each pair outside the windows contributes one to the signed product.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.clickProduct_table
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.clickProduct (S.table a b x) =
    ((∫ (k : PhyslibColdAtoms.Scattering.Space3) in S.labels, S.corr a b x k) + S.outside x) /
      ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.kickOutside`

Weight outside the union of both incident momentum windows.

```lean
def PhyslibColdAtoms.Scattering.kickOutside (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def kickOutside (x : SquareIntegrable) : ℝ := ∫ k in kickUnionᶜ, ‖x k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.kickOutside_nonneg`

Outside events have nonnegative weight.

```lean
theorem PhyslibColdAtoms.Scattering.kickOutside_nonneg (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  0 ≤ PhyslibColdAtoms.Scattering.kickOutside x
```

### `PhyslibColdAtoms.Scattering.kickWeight_add_outside`

The incident mass splits into admitted and rejected pairs.

```lean
theorem PhyslibColdAtoms.Scattering.kickWeight_add_outside
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.kickWeight x + PhyslibColdAtoms.Scattering.kickOutside x = ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.fullKickTable`

Joint probabilities on all incident pairs. A rejection at both
stations contributes to the double miss.

```lean
def PhyslibColdAtoms.Scattering.fullKickTable {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (i j : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
def fullKickTable (i j : Click) : ℝ :=
  ((∫ k in kickWindow, kickCounts a b x k i j) +
    (if i = none ∧ j = none then kickOutside x else 0)) / ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.fullKickTable_law`

Probabilities are nonnegative and sum to one even when the
admission probability is zero.

```lean
theorem PhyslibColdAtoms.Scattering.fullKickTable_law {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (hx : 0 < ‖x‖ ^ 2) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click),
      0 ≤ PhyslibColdAtoms.Scattering.fullKickTable a b x i j) ∧
    ∑ i, ∑ j, PhyslibColdAtoms.Scattering.fullKickTable a b x i j = 1
```

Hypotheses:

- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.fullKickTable_left`

The distribution of the first record is independent of the second pulse.

```lean
theorem PhyslibColdAtoms.Scattering.fullKickTable_left {α β β' : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (b' : PhyslibColdAtoms.Scattering.KickSetting β') (i : PhyslibQuantumMechanics.Bell.Click) :
  ∑ j, PhyslibColdAtoms.Scattering.fullKickTable a b x i j =
    ∑ j, PhyslibColdAtoms.Scattering.fullKickTable a b' x i j
```

### `PhyslibColdAtoms.Scattering.fullKickTable_right`

The distribution of the second record is independent of the first pulse.

```lean
theorem PhyslibColdAtoms.Scattering.fullKickTable_right {α β α' : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a' : PhyslibColdAtoms.Scattering.KickSetting α') (j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ i, PhyslibColdAtoms.Scattering.fullKickTable a b x i j =
    ∑ i, PhyslibColdAtoms.Scattering.fullKickTable a' b x i j
```

### `PhyslibColdAtoms.Scattering.kickCorr`

Unnormalised signed product at a given momentum label.

```lean
def PhyslibColdAtoms.Scattering.kickCorr {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def kickCorr (k : Space3) : ℝ := clickProduct (kickCounts a b x k)
```

### `PhyslibColdAtoms.Scattering.integrable_kickCorr`

The signed product is integrable over the admitted labels.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_kickCorr {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.IntegrableOn (PhyslibColdAtoms.Scattering.kickCorr a b x)
    PhyslibColdAtoms.Scattering.kickWindow MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.clickProduct_fullKickTable`

Each pair outside the windows contributes one to the signed product.

```lean
theorem PhyslibColdAtoms.Scattering.clickProduct_fullKickTable {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  PhyslibColdAtoms.Scattering.clickProduct (PhyslibColdAtoms.Scattering.fullKickTable a b x) =
    ((∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.kickWindow,
          PhyslibColdAtoms.Scattering.kickCorr a b x k) +
        PhyslibColdAtoms.Scattering.kickOutside x) /
      ‖x‖ ^ 2
```
