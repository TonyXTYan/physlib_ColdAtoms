# Averaging a conditional error over the disagreement count

Module `PhyslibColdAtoms.Scattering.BellFluctuations`, source [`PhyslibColdAtoms/Scattering/BellFluctuations.lean`](../../../PhyslibColdAtoms/Scattering/BellFluctuations.lean).

## Overview

The number of disagreements M in n independent trials has mean x = np.
A linear term in M − x has zero mean. For the relative deviation, the
mean of the quadratic term is (1 − p)/x. This controls a conditional
error estimate which varies with the count. The low-count tail is
charged separately.

## Key results

* `BellLaw.binMean_centered` and `BellLaw.binMean_variance` give the
  exact first and second central moments.
* `BellLaw.binMean_fluctuation_bound` combines the moments and a supplied
  tail bound to show that the unconditional error is at most 5%.

## Hypotheses

For the error bound, the mean is at least 12000. The given quadratic
estimate must hold at every attainable count, including the extra
allowance of one below 95% of the mean. The probability of that lower
tail must be at most 0.0001. The moment identities require no such
restrictions.

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_centered`

The deviation of the count from its mean has expectation zero.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_centered (n : ℕ) (p : ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m => ↑m - ↑n * p) = 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_variance`

The variance of the count is np(1 − p), including the deterministic endpoints.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_variance (n : ℕ) (p : ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m => (↑m - ↑n * p) ^ 2) = ↑n * p * (1 - p)
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_fluctuation_bound`

Average a quadratic upper bound on the conditional error. The
linear term cancels, and the separate lower tail adds at most 0.0001.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_fluctuation_bound {n : ℕ} {p x : ℝ} {g : ℕ → ℝ}
  (hp : p ∈ Set.Icc 0 1) (he : x = ↑n * p) (hx : 12000 ≤ x)
  (hg :
    ∀ m ≤ n,
      g m ≤ 498e-4 - 0.17 * ((↑m - x) / x) + ((↑m - x) / x) ^ 2 + if ↑m < 0.95 * x then 1 else 0)
  (ht :
    (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m => if ↑m < 0.95 * x then 1 else 0) ≤
      1e-4) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n p g ≤ 5e-2
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `he : x = ↑n * p`
- `hx : 12000 ≤ x`
- `hg : ∀ m ≤ n, g m ≤ 498e-4 - 0.17 * ((↑m - x) / x) + ((↑m - x) / x) ^ 2 + if ↑m < 0.95 * x then 1 else 0`
- `ht : (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m => if ↑m < 0.95 * x then 1 else 0) ≤ 1e-4`
