# Pairs of modes in an ideal classical field

Module `PhyslibColdAtoms.ClassicalField.GaussianPairs`, source [`PhyslibColdAtoms/ClassicalField/GaussianPairs.lean`](../../../PhyslibColdAtoms/ClassicalField/GaussianPairs.lean).

## Overview

A pair amplitude is a sum of products of two modes, with no complex conjugation.
We integrate against the product density `∏ᵢ (exp(-|zᵢ|²)/π)` from the ideal gas.
Integration by parts gives the two possible pairings with a conjugate amplitude.
When the coefficients are symmetric the two contributions are equal.

## Key results

* `average_mul`, `average_mul_conj`, `average_four` give the second and fourth moments,
  including repeated indices.
* `average_pair`, `pair_variance` give the mean and variance of a pair amplitude.
* `pair_variance_le` bounds the variance when each mode has its own scale.

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average`

Average over independent circular complex Gaussian modes of unit mean square.

```lean
def PhyslibColdAtoms.ClassicalField.GaussianPairs.average.{u_1} {ι : Type u_1} [Fintype ι]
  (f : (ι → ℂ) → ℂ) : ℂ
```

Definition:

```lean
noncomputable def average (f : (ι → ℂ) → ℂ) : ℂ :=
  ∫ z, (gaussian 0 1 z : ℂ) * f z
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.integrable`

In particular all polynomial moments used below are absolutely integrable.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.integrable.{u_1} {ι : Type u_1} [Fintype ι]
  {f : (ι → ℂ) → ℂ} (hf : Function.HasTemperateGrowth f) :
  MeasureTheory.Integrable (fun z => ↑(PhyslibColdAtoms.ClassicalField.gaussian 0 1 z) * f z)
    MeasureTheory.volume
```

Hypotheses:

- `hf : Function.HasTemperateGrowth f`

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_mul`

Two unconjugated amplitudes have zero average, even in the same mode.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_mul.{u_1} {ι : Type u_1} [Fintype ι]
  (i j : ι) : (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z => z i * z j) = 0
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_mul_conj`

The covariance is the identity.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_mul_conj.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (i j : ι) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z => z i * (starRingEnd ℂ) (z j)) =
    if i = j then 1 else 0
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_four`

The two pairings of a fourth moment. If all four indices coincide the result is two.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_four.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (i j k l : ι) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      z i * (z j * ((starRingEnd ℂ) (z k) * (starRingEnd ℂ) (z l)))) =
    ((if i = k then 1 else 0) * if j = l then 1 else 0) +
      (if i = l then 1 else 0) * if j = k then 1 else 0
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.pair`

The pair amplitude with coefficient matrix `A`.

```lean
def PhyslibColdAtoms.ClassicalField.GaussianPairs.pair.{u_1} {ι : Type u_1} [Fintype ι] (A : ι → ι → ℂ)
  (z : ι → ℂ) : ℂ
```

Definition:

```lean
noncomputable def pair (A : ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * (z i * z j)
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_pair`

The pair amplitude has zero mean.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_pair.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.GaussianPairs.average
      (PhyslibColdAtoms.ClassicalField.GaussianPairs.pair A) =
    0
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_pair_mul_conj`

Cross moment for two arbitrary coefficient matrices.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_pair_mul_conj.{u_1} {ι : Type u_1} [Fintype ι]
  (A B : ι → ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      PhyslibColdAtoms.ClassicalField.GaussianPairs.pair A z *
        (starRingEnd ℂ) (PhyslibColdAtoms.ClassicalField.GaussianPairs.pair B z)) =
    ∑ i, ∑ j, A i j * ((starRingEnd ℂ) (B i j) + (starRingEnd ℂ) (B j i))
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.pair_variance`

For symmetric coefficients the variance is twice the squared Hilbert–Schmidt norm.
The factor of two is independent of the number of modes.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.pair_variance.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ℂ) (hs : ∀ (i j : ι), A i j = A j i) :
  ∫ (z : ι → ℂ),
      PhyslibColdAtoms.ClassicalField.gaussian 0 1 z *
        ‖PhyslibColdAtoms.ClassicalField.GaussianPairs.pair A z‖ ^ 2 =
    2 * ∑ i, ∑ j, ‖A i j‖ ^ 2
```

Hypotheses:

- `hs : ∀ (i j : ι), A i j = A j i`

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_pair_scaled`

The mean remains zero under separate complex rescalings of the modes.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_pair_scaled.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ℂ) (s : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      PhyslibColdAtoms.ClassicalField.GaussianPairs.pair A fun i => s i * z i) =
    0
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.pair_variance_scaled`

Scaling the modes separately weights the squared coefficients by the two mean squares.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.pair_variance_scaled.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ℂ) (hs : ∀ (i j : ι), A i j = A j i) (s : ι → ℂ) :
  ∫ (z : ι → ℂ),
      PhyslibColdAtoms.ClassicalField.gaussian 0 1 z *
        ‖PhyslibColdAtoms.ClassicalField.GaussianPairs.pair A fun i => s i * z i‖ ^ 2 =
    2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 * (‖s i‖ ^ 2 * ‖s j‖ ^ 2)
```

Hypotheses:

- `hs : ∀ (i j : ι), A i j = A j i`

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.pair_variance_le`

If every mode has mean square at most `n`, the variance is at most
`2 n²` times the squared Hilbert–Schmidt norm of the symmetric coefficient matrix.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.pair_variance_le.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ℂ) (hs : ∀ (i j : ι), A i j = A j i) (s : ι → ℂ) {n : ℝ}
  (hn : ∀ (i : ι), ‖s i‖ ^ 2 ≤ n) :
  ∫ (z : ι → ℂ),
      PhyslibColdAtoms.ClassicalField.gaussian 0 1 z *
        ‖PhyslibColdAtoms.ClassicalField.GaussianPairs.pair A fun i => s i * z i‖ ^ 2 ≤
    2 * n ^ 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2
```

Hypotheses:

- `hs : ∀ (i j : ι), A i j = A j i`
- `hn : ∀ (i : ι), ‖s i‖ ^ 2 ≤ n`
