# A finite Mills bound for the binomial upper tail

Module `PhyslibColdAtoms.Scattering.BinomialMills`, source [`PhyslibColdAtoms/Scattering/BinomialMills.lean`](../../../PhyslibColdAtoms/Scattering/BinomialMills.lean).

## Overview

The ratio of a tail probability to its first point mass can be bounded
by a rational function. At a count `k`, write `d = 2 / √n`,
`y = d * (k - n*q)` and `A = d² * q * (n - k)`. Multiply the point mass
by `d * (1 - q) * k * millsRatio y A b`. The resulting quantity drops by
at least the point mass at each step. The upper tail bound follows by
telescoping over the finite support.

## Key results

* `BellLaw.binMean_upper_shifted` permits any shift satisfying
  `BellLaw.millsCondition` at the first count.
* `BellLaw.binMean_upper_ratio` bounds any statistic dominated by an
  upper tail indicator in terms of one point mass.

## Hypotheses

The success probability is at most one half, the step size is positive
and at most 0.025, and the first scaled deviation is positive. The
shift 0.83 works from 1.66 onwards. The shift 0.85 also covers 1.57.

### `PhyslibColdAtoms.Scattering.BellLaw.millsRatio`

Rational factor for the discrete upper tail. The default shift 0.83
makes the one-step inequality valid down to a scaled deviation of 1.66.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.millsRatio (y A : ℝ) (b : ℝ := 0.83) : ℝ
```

Definition:

```lean
def millsRatio (y A : ℝ) (b : ℝ := 0.83) : ℝ := (y + b) / (y * (y + b) + A)
```

### `PhyslibColdAtoms.Scattering.BellLaw.millsCondition`

A sufficient condition on the shift at the start of the upper tail.
The step size is at most 0.025 and the success probability at most 0.5.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.millsCondition (y b : ℝ) : Prop
```

Definition:

```lean
def millsCondition (y b : ℝ) : Prop :=
  0 < y ∧ 0.025 ≤ b ∧ 2 ≤ (b - 0.025) * y + b^2 - 0.0125 * b - 0.025^2
```

### `PhyslibColdAtoms.Scattering.BellLaw.millsCondition.mono`

A shift valid at one count remains valid at all larger counts.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.millsCondition.mono {y z b : ℝ}
  (h : PhyslibColdAtoms.Scattering.BellLaw.millsCondition y b) (hy : y ≤ z) :
  PhyslibColdAtoms.Scattering.BellLaw.millsCondition z b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BellLaw.millsCondition y b`
- `hy : y ≤ z`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_shifted`

The binomial upper tail from `r` onwards, controlled by its first
mass times an explicit rational factor. Setting `d = 2 / √n` gives the
required scaling identity as soon as `n` is positive.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_shifted {n r : ℕ} {q d b : ℝ} (hr : r ≤ n)
  (hq : q ∈ Set.Icc 0 0.5) (hd : d ∈ Set.Ioc 0 25e-3) (hn : d ^ 2 * ↑n = 4)
  (hy : PhyslibColdAtoms.Scattering.BellLaw.millsCondition (d * (↑r - ↑n * q)) b) {g : ℕ → ℝ}
  (h : ∀ k ≤ n, g k ≤ if r ≤ k then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n q g ≤
    PhyslibColdAtoms.Scattering.BellLaw.binMass n q r * (d * (1 - q) * ↑r) *
      PhyslibColdAtoms.Scattering.BellLaw.millsRatio (d * (↑r - ↑n * q)) (d ^ 2 * q * (↑n - ↑r)) b
```

Hypotheses:

- `hr : r ≤ n`
- `hq : q ∈ Set.Icc 0 0.5`
- `hd : d ∈ Set.Ioc 0 25e-3`
- `hn : d ^ 2 * ↑n = 4`
- `hy : PhyslibColdAtoms.Scattering.BellLaw.millsCondition (d * (↑r - ↑n * q)) b`
- `h : ∀ k ≤ n, g k ≤ if r ≤ k then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_ratio`

At scaled deviations of at least 1.66 the default shift suffices.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_ratio {n r : ℕ} {q d : ℝ} (hr : r ≤ n)
  (hq : q ∈ Set.Icc 0 0.5) (hd : d ∈ Set.Ioc 0 25e-3) (hn : d ^ 2 * ↑n = 4)
  (hy : 1.66 ≤ d * (↑r - ↑n * q)) {g : ℕ → ℝ} (h : ∀ k ≤ n, g k ≤ if r ≤ k then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n q g ≤
    PhyslibColdAtoms.Scattering.BellLaw.binMass n q r * (d * (1 - q) * ↑r) *
      PhyslibColdAtoms.Scattering.BellLaw.millsRatio (d * (↑r - ↑n * q)) (d ^ 2 * q * (↑n - ↑r))
```

Hypotheses:

- `hr : r ≤ n`
- `hq : q ∈ Set.Icc 0 0.5`
- `hd : d ∈ Set.Ioc 0 25e-3`
- `hn : d ^ 2 * ↑n = 4`
- `hy : 1.66 ≤ d * (↑r - ↑n * q)`
- `h : ∀ k ≤ n, g k ≤ if r ≤ k then 1 else 0`
