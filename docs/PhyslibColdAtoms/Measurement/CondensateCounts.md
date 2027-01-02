# Counting the two spin ports of a condensate

Module `PhyslibColdAtoms.Measurement.CondensateCounts`, source [`PhyslibColdAtoms/Measurement/CondensateCounts.lean`](../../../PhyslibColdAtoms/Measurement/CondensateCounts.lean).

## Overview

The count k in the negative spin port leaves N − k in the positive
port. Every count from 0 to N contributes to one of two parities.
For either fully polarised input and an equatorial analyser, the
binomial weight of each parity is one half for every N > 0.

## Key results

* `sum_weight_pow` evaluates the two-port generating function.
* `sum_sign_weight` gives the alternating sum and `sum_parity_weight`
  separates the even and odd counts.

The vacuum has even parity with certainty and needs separate treatment.

### `PhyslibColdAtoms.CondensateBell.parity`

Even counts give false (+1) and odd counts give true (−1).

```lean
def PhyslibColdAtoms.CondensateBell.parity (k : ℕ) : Bool
```

Definition:

```lean
def parity (k : ℕ) : Bool := decide (Odd k)
```

### `PhyslibColdAtoms.CondensateBell.parity_even`

```lean
theorem PhyslibColdAtoms.CondensateBell.parity_even (k : ℕ) :
  PhyslibColdAtoms.CondensateBell.parity k = false ↔ Even k
```

### `PhyslibColdAtoms.CondensateBell.parity_odd`

```lean
theorem PhyslibColdAtoms.CondensateBell.parity_odd (k : ℕ) :
  PhyslibColdAtoms.CondensateBell.parity k = true ↔ Odd k
```

### `PhyslibColdAtoms.CondensateBell.sign_parity`

The product of the N single-atom signs is fixed by the count.

```lean
theorem PhyslibColdAtoms.CondensateBell.sign_parity (k : ℕ) :
  PhyslibQuantumMechanics.Circuit.sign (PhyslibColdAtoms.CondensateBell.parity k) = (-1) ^ k
```

### `PhyslibColdAtoms.CondensateBell.weight`

Binomial weight of a count at a balanced splitter.

```lean
def PhyslibColdAtoms.CondensateBell.weight (N k : ℕ) : ℝ
```

Definition:

```lean
def weight (N k : ℕ) : ℝ := N.choose k / (2 : ℝ) ^ N
```

### `PhyslibColdAtoms.CondensateBell.weight_nonneg`

```lean
theorem PhyslibColdAtoms.CondensateBell.weight_nonneg (N k : ℕ) :
  0 ≤ PhyslibColdAtoms.CondensateBell.weight N k
```

### `PhyslibColdAtoms.CondensateBell.sum_weight_pow`

Weight every negative-port atom by s and every positive-port atom by t.

```lean
theorem PhyslibColdAtoms.CondensateBell.sum_weight_pow (N : ℕ) (s t : ℝ) :
  ∑ k ∈ Finset.range (N + 1), PhyslibColdAtoms.CondensateBell.weight N k * (s ^ k * t ^ (N - k)) =
    ((s + t) / 2) ^ N
```

### `PhyslibColdAtoms.CondensateBell.sum_weight`

```lean
theorem PhyslibColdAtoms.CondensateBell.sum_weight (N : ℕ) :
  ∑ k ∈ Finset.range (N + 1), PhyslibColdAtoms.CondensateBell.weight N k = 1
```

### `PhyslibColdAtoms.CondensateBell.sum_sign_weight`

```lean
theorem PhyslibColdAtoms.CondensateBell.sum_sign_weight {N : ℕ} (hN : 0 < N) :
  ∑ k ∈ Finset.range (N + 1),
      PhyslibQuantumMechanics.Circuit.sign (PhyslibColdAtoms.CondensateBell.parity k) *
        PhyslibColdAtoms.CondensateBell.weight N k =
    0
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibColdAtoms.CondensateBell.sum_parity_weight`

Half the weight is in each parity class even for odd total population.

```lean
theorem PhyslibColdAtoms.CondensateBell.sum_parity_weight {N : ℕ} (hN : 0 < N) (a : Bool) :
  (∑ k ∈ Finset.range (N + 1),
      if PhyslibColdAtoms.CondensateBell.parity k = a then
        PhyslibColdAtoms.CondensateBell.weight N k
      else 0) =
    1 / 2
```

Hypotheses:

- `hN : 0 < N`
