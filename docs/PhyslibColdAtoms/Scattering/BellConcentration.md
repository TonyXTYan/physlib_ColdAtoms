# Concentration for the number of changes and for small sign samples

Module `PhyslibColdAtoms.Scattering.BellConcentration`, source [`PhyslibColdAtoms/Scattering/BellConcentration.lean`](../../../PhyslibColdAtoms/Scattering/BellConcentration.lean).

## Overview

A fixed run produces a random number of changes in the Bell score.
An exponential bound controls the chance of too few changes. When the
observed count is small, Hoeffding's inequality also controls the
conditional sign test. Both estimates apply directly to finite binomial
averages, including laws with probability zero or one.

## Key results

* `BellLaw.binMean_few` spends at most one part in a thousand on the
  lower tail of the change count.
* `BellLaw.binMean_low` controls a fixed relative shortfall at larger means.
* `BellLaw.binMean_small` bounds the upper tail at 2.5 times the fair
  sign standard deviation by 0.049.

## Hypotheses

The lower tails use a positive mean count, at least 12000 for the
relative bound. The upper tail uses a positive number of draws.
All assume a common probability in [0,1].
No asymptotic approximation enters either estimate.

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_small`

A bound for a binomial upper tail, useful even below the range of
the sharper estimate based on individual masses.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_small {m : ℕ} {q : ℝ} (hm : 0 < m)
  (hq : q ∈ Set.Icc 0 1) {g : ℕ → ℝ}
  (h : ∀ k ≤ m, g k ≤ if 2.5 * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤ 49e-3
```

Hypotheses:

- `hm : 0 < m`
- `hq : q ∈ Set.Icc 0 1`
- `h : ∀ k ≤ m, g k ≤ if 2.5 * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_few`

A run of n incident pairs has fewer than np − 3.75√(np) changes
with probability at most 0.001 when the change probability is p.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_few (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (hx : 0 < ↑n * p) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m =>
      if ↑m < ↑n * p - 3.75 * √(↑n * p) then 1 else 0) ≤
    1e-3
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hx : 0 < ↑n * p`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_low`

With at least 12000 expected changes, a shortfall of more than
5% has probability at most one part in ten thousand.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_low (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (hx : 12000 ≤ ↑n * p) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m => if ↑m < 0.95 * (↑n * p) then 1 else 0) ≤
    1e-4
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hx : 12000 ≤ ↑n * p`
