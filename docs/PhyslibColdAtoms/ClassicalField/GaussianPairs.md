# Pairs and triples of modes in an ideal classical field

Module `PhyslibColdAtoms.ClassicalField.GaussianPairs`, source [`PhyslibColdAtoms/ClassicalField/GaussianPairs.lean`](../../../PhyslibColdAtoms/ClassicalField/GaussianPairs.lean).

## Overview

Write the modes of an ideal classical field as `sᵢ zᵢ`, where the `zᵢ` are independent
circular complex Gaussians of unit mean square. We integrate against the product density
`∏ᵢ (exp(-|zᵢ|²)/π)`. The mean square of the scaled mode is `|sᵢ|²`.

Pair and triple amplitudes sum over ordered indices, with no complex conjugation.
Integration by parts gives two ways to match a pair to a conjugate pair and six ways
to match a triple. Repeated indices keep their multiplicities. For symmetric coefficients
these contributions are equal, giving factors of two and six in the variances.

## Key results

* `average_mul`, `average_mul_conj`, `average_four` give the second and fourth moments,
  including repeated indices.
* `average_pair`, `pair_variance` give the mean and variance of a pair amplitude.
* `pair_variance_le` bounds the variance when each mode has its own scale.
* `average_six_scaled` matches three amplitudes to three conjugates at arbitrary mode scales.
* `average_triple_mul_conj_scaled` gives the interference of two cubic amplitudes.
* `triple_variance_scaled` gives the variance for symmetric coefficients.
* `two_mode_interference` shows how the relative phase changes the mean intensity.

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

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.sixPairings`

Count all bijections from the three positions on the left to those on the right
that match equal mode indices. Equal indices still occupy distinct positions.

```lean
def PhyslibColdAtoms.ClassicalField.GaussianPairs.sixPairings.{u_1} {ι : Type u_1} [DecidableEq ι]
  (i j k l m n : ι) : ℂ
```

Definition:

```lean
def sixPairings (i j k l m n : ι) : ℂ :=
  (if i = l ∧ j = m ∧ k = n then 1 else 0) + (if i = l ∧ j = n ∧ k = m then 1 else 0) +
  ((if i = m ∧ j = l ∧ k = n then 1 else 0) + (if i = m ∧ j = n ∧ k = l then 1 else 0)) +
  ((if i = n ∧ j = l ∧ k = m then 1 else 0) + (if i = n ∧ j = m ∧ k = l then 1 else 0))
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_six`

The sixth moment of three amplitudes and three conjugates. Pair the first amplitude
with each conjugate in turn, leaving the two pairings of a fourth moment.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_six.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (i j k l m n : ι) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      z i * (z j * z k) * (starRingEnd ℂ) (z l * (z m * z n))) =
    PhyslibColdAtoms.ClassicalField.GaussianPairs.sixPairings i j k l m n
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_six_scaled`

For three amplitudes and three conjugates each matching contributes the product
of three mean squares. The complex scales may be zero.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_six_scaled.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (s : ι → ℂ) (i j k l m n : ι) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      s i * z i * (s j * z j * (s k * z k)) *
        (starRingEnd ℂ) (s l * z l * (s m * z m * (s n * z n)))) =
    ↑(‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2)) *
      PhyslibColdAtoms.ClassicalField.GaussianPairs.sixPairings i j k l m n
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_mixed_mul_conj_scaled`

A cubic monomial with one conjugate also reduces to the sixth moment.
The two conjugated slots change sides in the list of matchings.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_mixed_mul_conj_scaled.{u_1} {ι : Type u_1}
  [Fintype ι] [DecidableEq ι] (s : ι → ℂ) (i j k l m n : ι) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      s i * z i * (s j * z j) * (starRingEnd ℂ) (s k * z k) *
        (starRingEnd ℂ) (s l * z l * (s m * z m) * (starRingEnd ℂ) (s n * z n))) =
    ↑(‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s n‖ ^ 2)) *
      PhyslibColdAtoms.ClassicalField.GaussianPairs.sixPairings i j n l m k
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.mean_sixth_power`

The sixth absolute moment of a single mode is six times the cube of its mean square.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.mean_sixth_power.{u_1} {ι : Type u_1} [Fintype ι]
  (i : ι) (a : ℂ) :
  ∫ (z : ι → ℂ), PhyslibColdAtoms.ClassicalField.gaussian 0 1 z * ‖a * z i‖ ^ 6 = 6 * ‖a‖ ^ 6
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.permutationSum`

The sum of the six entries with permuted indices, without a factor of one sixth.

```lean
def PhyslibColdAtoms.ClassicalField.GaussianPairs.permutationSum.{u_1} {ι : Type u_1}
  (B : ι → ι → ι → ℂ) (i j k : ι) : ℂ
```

Definition:

```lean
def permutationSum (B : ι → ι → ι → ℂ) (i j k : ι) : ℂ :=
  B i j k + B i k j + (B j i k + B k i j) + (B j k i + B k j i)
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.triple`

The cubic amplitude with coefficients on ordered triples of modes.

```lean
def PhyslibColdAtoms.ClassicalField.GaussianPairs.triple.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ι → ℂ) (z : ι → ℂ) : ℂ
```

Definition:

```lean
noncomputable def triple (A : ι → ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, A i j k * (z i * (z j * z k))
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_triple_scaled`

The cubic amplitude has zero mean at any mode scales.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_triple_scaled.{u_1} {ι : Type u_1} [Fintype ι]
  (A : ι → ι → ι → ℂ) (s : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      PhyslibColdAtoms.ClassicalField.GaussianPairs.triple A fun i => s i * z i) =
    0
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.average_triple_mul_conj_scaled`

Interference of two cubic amplitudes with arbitrary complex coefficients.
Each ordered triple is weighted by the product of its three mean squares.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.average_triple_mul_conj_scaled.{u_1} {ι : Type u_1}
  [Fintype ι] (A B : ι → ι → ι → ℂ) (s : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.GaussianPairs.average fun z =>
      (PhyslibColdAtoms.ClassicalField.GaussianPairs.triple A fun i => s i * z i) *
        (starRingEnd ℂ)
          (PhyslibColdAtoms.ClassicalField.GaussianPairs.triple B fun i => s i * z i)) =
    ∑ i,
      ∑ j,
        ∑ k,
          A i j k *
            (↑(‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2)) *
              (starRingEnd ℂ)
                (PhyslibColdAtoms.ClassicalField.GaussianPairs.permutationSum B i j k))
```

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.triple_variance_scaled`

For symmetric coefficients, all six permutations contribute equally to the variance.
The two adjacent swaps generate all permutations of three indices.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.triple_variance_scaled.{u_1} {ι : Type u_1}
  [Fintype ι] (A : ι → ι → ι → ℂ) (h₁₂ : ∀ (i j k : ι), A i j k = A j i k)
  (h₂₃ : ∀ (i j k : ι), A i j k = A i k j) (s : ι → ℂ) :
  ∫ (z : ι → ℂ),
      PhyslibColdAtoms.ClassicalField.gaussian 0 1 z *
        ‖PhyslibColdAtoms.ClassicalField.GaussianPairs.triple A fun i => s i * z i‖ ^ 2 =
    6 * ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 * (‖s i‖ ^ 2 * (‖s j‖ ^ 2 * ‖s k‖ ^ 2))
```

Hypotheses:

- `h₁₂ : ∀ (i j k : ι), A i j k = A j i k`
- `h₂₃ : ∀ (i j k : ι), A i j k = A i k j`

### `PhyslibColdAtoms.ClassicalField.GaussianPairs.two_mode_interference`

Two cubic amplitudes share the term `x²y` but have different pure cubes.
Only their common term interferes. Equal unit coefficients give 20 and opposite ones give 12.

```lean
theorem PhyslibColdAtoms.ClassicalField.GaussianPairs.two_mode_interference (a b : ℂ) :
  ∫ (z : Bool → ℂ),
      PhyslibColdAtoms.ClassicalField.gaussian 0 1 z *
        ‖a * (z false ^ 3 + z false ^ 2 * z true) + b * (z true ^ 3 + z true * z false ^ 2)‖ ^ 2 =
    6 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * ‖a + b‖ ^ 2
```
