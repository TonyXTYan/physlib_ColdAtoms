# A local upper bound for the binomial law

Module `PhyslibColdAtoms.Scattering.BinomialMass`, source [`PhyslibColdAtoms/Scattering/BinomialMass.lean`](../../../PhyslibColdAtoms/Scattering/BinomialMass.lean).

## Overview

At the empirical success rate, monotonicity of the Stirling sequence bounds
the largest possible mass of an interior count. A change of success rate
costs an exponential factor. The binary Pinsker inequality controls this
factor using only the deviation of the count from its mean.

## Key results

* `BellLaw.binMass_peak` bounds the mass at its maximising parameter.
* `BellLaw.binMass_gaussian` gives a finite Gaussian upper envelope on the
  high side of the mean.

## Hypotheses

The count lies strictly between zero and the number of trials.
The Gaussian envelope assumes a positive success probability at most
the observed fraction of successes. It uses no limit approximation.

### `PhyslibColdAtoms.Scattering.BellLaw.binMass_peak`

The binomial mass at its empirical success rate is at most the
reciprocal of the Gaussian normalisation at that rate.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMass_peak {n k : ℕ} (hk : 0 < k) (hn : k < n) :
  PhyslibColdAtoms.Scattering.BellLaw.binMass n (↑k / ↑n) k * √(2 * Real.pi * ↑k * (↑n - ↑k) / ↑n) ≤
    1
```

Hypotheses:

- `hk : 0 < k`
- `hn : k < n`

### `PhyslibColdAtoms.Scattering.BellLaw.binMass_gaussian`

A finite local bound above the mean. The exponential uses the worst
possible standard deviation of a binomial count, namely `√n / 2`.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMass_gaussian {n k : ℕ} {q : ℝ} (hk : 0 < k) (hn : k < n)
  (hq : 0 < q) (hle : q ≤ ↑k / ↑n) :
  PhyslibColdAtoms.Scattering.BellLaw.binMass n q k * √(2 * Real.pi * ↑k * (↑n - ↑k) / ↑n) ≤
    Real.exp (-(2 / √↑n * (↑k - ↑n * q)) ^ 2 / 2)
```

Hypotheses:

- `hk : 0 < k`
- `hn : k < n`
- `hq : 0 < q`
- `hle : q ≤ ↑k / ↑n`
