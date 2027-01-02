# Finite one-sided binomial evidence bounds

Module `PhyslibColdAtoms.Scattering.BinomialTails`, source [`PhyslibColdAtoms/Scattering/BinomialTails.lean`](../../../PhyslibColdAtoms/Scattering/BinomialTails.lean).

## Overview

An upper event starts at the first count whose deviation is at least
`a * √m / 2`. Rounding up adds less than one count. Combining the local
mass estimate with the discrete Mills bound at that count controls the
entire upper tail without evaluating a sum with thousands of terms.
Reflection gives the corresponding test for negative deviations.

## Key results

* `BellLaw.binMean_upper_scaled` combines a rational Mills factor with
  a bound on the displacement caused by rounding the count.
* `BellLaw.binMean_upper_central` gives an explicit bound as a function
  of the scaled cut-off between 1.66 and 1.7.
* `BellLaw.binMean_upper_five` gives the one-sided 5% bound at 1.662.
* `BellLaw.binMean_upper_margin` gives 4.9% at 1.675, leaving 0.1% for
  a separate low-count event.
* `BellLaw.binMean_upper_fine` covers cut-offs from 1.57 to 1.76 for
  samples of at least 11400 trials.

## Hypotheses

The count has a binomial law with at least 6400 independent trials.
The numerical bounds assume a success probability between 0.47 and 0.5.
The finer estimate requires at least 11400 trials and a probability between
0.48 and 0.5. The scale is half the square root of the trial count, an
upper bound on the standard deviation.
A statistic need only be bounded above by the specified indicator.

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_scaled`

A finite upper tail estimate with adjustable constants. The maximum
step size `d` bounds `2 / √m` and `z` bounds the rise of the success
fraction above `q` at the first admissible count. The shift `b` controls
the Mills bound. The constants `t` and `c` bound its denominator term
and the local Gaussian prefactor, respectively.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_scaled {m : ℕ} {q a b d z t c : ℝ}
  (hd : d ∈ Set.Ioc 0 25e-3) (hm : 4 ≤ d ^ 2 * ↑m) (hq : q ∈ Set.Ioc 0 0.5) (ha : 1 ≤ a)
  (hb : PhyslibColdAtoms.Scattering.BellLaw.millsCondition a b) (hz : d * (a + d) ≤ 4 * z)
  (ht : t ∈ Set.Ioc 0 1) (hl : t ≤ 4 * q * (1 - q - z)) (hc : 0 ≤ c)
  (hC : 1 + 2 * z ≤ 2 * Real.pi * c ^ 2 * (1 - 2 * z)) {g : ℕ → ℝ}
  (h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤
    Real.exp (-a ^ 2 / 2) * c * PhyslibColdAtoms.Scattering.BellLaw.millsRatio a t b
```

Hypotheses:

- `hd : d ∈ Set.Ioc 0 25e-3`
- `hm : 4 ≤ d ^ 2 * ↑m`
- `hq : q ∈ Set.Ioc 0 0.5`
- `ha : 1 ≤ a`
- `hb : PhyslibColdAtoms.Scattering.BellLaw.millsCondition a b`
- `hz : d * (a + d) ≤ 4 * z`
- `ht : t ∈ Set.Ioc 0 1`
- `hl : t ≤ 4 * q * (1 - q - z)`
- `hc : 0 ≤ c`
- `hC : 1 + 2 * z ≤ 2 * Real.pi * c ^ 2 * (1 - 2 * z)`
- `h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_central`

A one-sided finite binomial bound for a range of central cut-offs.
Rounding the real threshold up to the next attainable count is included.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_central {m : ℕ} {q a : ℝ} (hm : 6400 ≤ m)
  (hq : q ∈ Set.Icc 0.47 0.5) (ha : a ∈ Set.Icc 1.66 1.7) {g : ℕ → ℝ}
  (h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤
    Real.exp (-a ^ 2 / 2) * 0.4083 * PhyslibColdAtoms.Scattering.BellLaw.millsRatio a 0.974
```

Hypotheses:

- `hm : 6400 ≤ m`
- `hq : q ∈ Set.Icc 0.47 0.5`
- `ha : a ∈ Set.Icc 1.66 1.7`
- `h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_fine`

For a larger minimum sample size and success probabilities closer to
one half the rounded threshold admits a smaller prefactor. The shift
0.85 covers a wider range of cut-offs, down to 1.57.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_fine {m : ℕ} {q a : ℝ} (hm : 11400 ≤ m)
  (hq : q ∈ Set.Icc 0.48 0.5) (ha : a ∈ Set.Icc 1.57 1.76) {g : ℕ → ℝ}
  (h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤
    Real.exp (-a ^ 2 / 2) * 0.406 * ((a + 0.85) / (a * (a + 0.85) + 0.981))
```

Hypotheses:

- `hm : 11400 ≤ m`
- `hq : q ∈ Set.Icc 0.48 0.5`
- `ha : a ∈ Set.Icc 1.57 1.76`
- `h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_central_le`

A rational certificate for a chosen cut-off and error target.
Any lower Taylor sum for the positive exponential suffices.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_central_le {m : ℕ} {q a p : ℝ} (hm : 6400 ≤ m)
  (hq : q ∈ Set.Icc 0.47 0.5) (ha : a ∈ Set.Icc 1.66 1.7) (hp : 0 ≤ p) (t : ℕ)
  (ht :
    0.4083 * PhyslibColdAtoms.Scattering.BellLaw.millsRatio a 0.974 ≤
      (∑ i ∈ Finset.range t, (a ^ 2 / 2) ^ i / ↑i.factorial) * p)
  {g : ℕ → ℝ} (h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤ p
```

Hypotheses:

- `hm : 6400 ≤ m`
- `hq : q ∈ Set.Icc 0.47 0.5`
- `ha : a ∈ Set.Icc 1.66 1.7`
- `hp : 0 ≤ p`
- `ht : 0.4083 * PhyslibColdAtoms.Scattering.BellLaw.millsRatio a 0.974 ≤ (∑ i ∈ Finset.range t, (a ^ 2 / 2) ^ i / ↑i.factorial) * p`
- `h : ∀ k ≤ m, g k ≤ if a * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_five`

A one-sided 5% guarantee for a deviation of 1.662 on the upper scale.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_five {m : ℕ} {q : ℝ} (hm : 6400 ≤ m)
  (hq : q ∈ Set.Icc 0.47 0.5) {g : ℕ → ℝ}
  (h : ∀ k ≤ m, g k ≤ if 1.662 * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤ 5e-2
```

Hypotheses:

- `hm : 6400 ≤ m`
- `hq : q ∈ Set.Icc 0.47 0.5`
- `h : ∀ k ≤ m, g k ≤ if 1.662 * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_margin`

A one-sided 4.9% guarantee, leaving a margin of 0.1 percentage points
for a separate exceptional event.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_upper_margin {m : ℕ} {q : ℝ} (hm : 6400 ≤ m)
  (hq : q ∈ Set.Icc 0.47 0.5) {g : ℕ → ℝ}
  (h : ∀ k ≤ m, g k ≤ if 1.675 * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean m q g ≤ 49e-3
```

Hypotheses:

- `hm : 6400 ≤ m`
- `hq : q ∈ Set.Icc 0.47 0.5`
- `h : ∀ k ≤ m, g k ≤ if 1.675 * √↑m ≤ 2 * (↑k - ↑m * q) then 1 else 0`
