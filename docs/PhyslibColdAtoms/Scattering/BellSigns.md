# A fixed-count sign test for Bell evidence

Module `PhyslibColdAtoms.Scattering.BellSigns`, source [`PhyslibColdAtoms/Scattering/BellSigns.lean`](../../../PhyslibColdAtoms/Scattering/BellSigns.lean).

## Overview

Count the disagreements M and the positive changes K in all n records.
Reject the local model if M is positive and the signed total 2K − M is
at least 1.662√M for M ≥ 6400, or 2.5√M for smaller counts. The same
decision can be taken with integer arithmetic. Equal scores contribute
zero to both counts. They still use up trials, including double misses.

## Key results

* `BellLaw.signReject` is the rejection event on the original records.
* `BellLaw.signDecision_iff` verifies an integer implementation.
* `BellLaw.signReject_iff` connects it to the observed counts.

## Hypotheses

Prespecify n and the entire decision rule. No sampling law is needed
for the equivalence. Error bounds use independent, identically
distributed incident pairs and independent fair settings.

### `PhyslibColdAtoms.Scattering.BellLaw.signCut`

Threshold coefficient on the signed total for m disagreements.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.signCut (m : ℕ) : ℝ
```

Definition:

```lean
def signCut (m : ℕ) : ℝ := if 6400 ≤ m then 1.662 else 2.5
```

### `PhyslibColdAtoms.Scattering.BellLaw.signRegion`

Rejection region in the two counts, ordered as (disagreements,
positive changes). Zero disagreements always lead to acceptance.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.signRegion : Set (ℕ × ℕ)
```

Definition:

```lean
def signRegion : Set (ℕ × ℕ) :=
  {z | 0 < z.1 ∧ signCut z.1 * Real.sqrt z.1 ≤ 2 * (z.2 : ℝ) - z.1}
```

### `PhyslibColdAtoms.Scattering.BellLaw.signReject`

Rejection event with a fixed number of incident pairs.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.signReject (n : ℕ) :
  Set (Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)
```

Definition:

```lean
def signReject (n : ℕ) : Set (Fin n → Shot) :=
  {r | (activeCount r, plusCount r) ∈ signRegion}
```

### `PhyslibColdAtoms.Scattering.BellLaw.signDecision`

Exact decision on the two counts. Use unbounded integers for the
products. An explicit sign check precedes squaring.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.signDecision (m k : ℕ) : Bool
```

Definition:

```lean
def signDecision (m k : ℕ) : Bool :=
  decide (0 < m ∧ m < 2 * k ∧
    (if 6400 ≤ m then 831 else 1250) ^ 2 * m ≤ (500 * (2 * k - m)) ^ 2)
```

### `PhyslibColdAtoms.Scattering.BellLaw.signDecision_iff`

The integer rule gives exactly the real threshold, including ties.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.signDecision_iff (m k : ℕ) :
  PhyslibColdAtoms.Scattering.BellLaw.signDecision m k = true ↔
    (m, k) ∈ PhyslibColdAtoms.Scattering.BellLaw.signRegion
```

### `PhyslibColdAtoms.Scattering.BellLaw.signReject_iff`

Decision on the two observed totals for the original run.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.signReject_iff {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  r ∈ PhyslibColdAtoms.Scattering.BellLaw.signReject n ↔
    PhyslibColdAtoms.Scattering.BellLaw.signDecision
        (PhyslibColdAtoms.Scattering.BellLaw.activeCount r)
        (PhyslibColdAtoms.Scattering.BellLaw.plusCount r) =
      true
```
