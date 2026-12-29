# Binomial averages for signed Bell records

Module `PhyslibColdAtoms.Scattering.BellBinomial`, source [`PhyslibColdAtoms/Scattering/BellBinomial.lean`](../../../PhyslibColdAtoms/Scattering/BellBinomial.lean).

## Overview

Records with opposite scores contribute one of two signs to the Bell
statistic. The number of such records has a binomial law. Given that
number, the number of positive changes also has a binomial law. These
finite averages use natural indices and real weights so the same
formula applies at zero counts and at both endpoint probabilities.

## Key results

* `BellLaw.binMean_eq_integral` identifies the average with the
  integral against the binomial measure in Mathlib.
* `BellLaw.binMass_sum` normalises the weights.
* `BellLaw.binMean_succ` adds one independent draw to an average.
* `BellLaw.binMean_pow` evaluates the probability generating function.
* `BellLaw.binMean_reflect` exchanges the two signs.
* `BellLaw.binMean_mono_param` compares upper tails at different
  probabilities of a positive sign.

## Hypotheses

The order comparisons assume probabilities in [0,1]. Normalisation
and the recurrence are polynomial identities over the reals. The
binomial law describes a fixed number of independent draws with a
common probability of success.

### `PhyslibColdAtoms.Scattering.BellLaw.binMass`

Probability of exactly k successes in n independent draws.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.binMass (n : ℕ) (q : ℝ) (k : ℕ) : ℝ
```

Definition:

```lean
def binMass (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean`

Average a function of the number of successes, including zero.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.binMean (n : ℕ) (q : ℝ) (g : ℕ → ℝ) : ℝ
```

Definition:

```lean
def binMean (n : ℕ) (q : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), binMass n q k * g k
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMass_eq_singleton`

On the probability interval these weights agree with the
singletons of the binomial measure in Mathlib.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMass_eq_singleton (n k : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
  PhyslibColdAtoms.Scattering.BellLaw.binMass n q k =
    (ProbabilityTheory.binomial n ⟨q, hq⟩).real {k}
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_eq_integral`

The finite sum computes the binomial integral, including at the
two degenerate probabilities.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_eq_integral (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
  (g : ℕ → ℝ) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n q g =
    ∫ (k : ℕ), g k ∂ProbabilityTheory.binomial n ⟨q, hq⟩
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.binMass_nonneg`

Each weight is nonnegative for every probability, including both endpoints.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMass_nonneg {q : ℝ} (hq : q ∈ Set.Icc 0 1) (n k : ℕ) :
  0 ≤ PhyslibColdAtoms.Scattering.BellLaw.binMass n q k
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.binMass_sum`

The binomial expansion gives total probability one.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMass_sum (n : ℕ) (q : ℝ) :
  ∑ k ∈ Finset.range (n + 1), PhyslibColdAtoms.Scattering.BellLaw.binMass n q k = 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_const`

The mean of a constant is that constant.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_const (n : ℕ) (q c : ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n q fun x => c) = c
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_zero`

In the absence of draws the number of successes is zero.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_zero (q : ℝ) (g : ℕ → ℝ) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean 0 q g = g 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_mono`

Compare two averages by comparing only the attainable counts.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_mono {n : ℕ} {q : ℝ} {g f : ℕ → ℝ}
  (hq : q ∈ Set.Icc 0 1) (h : ∀ k ≤ n, g k ≤ f k) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n q g ≤
    PhyslibColdAtoms.Scattering.BellLaw.binMean n q f
```

Hypotheses:

- `hq : q ∈ Set.Icc 0 1`
- `h : ∀ k ≤ n, g k ≤ f k`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_mul`

Pull a constant factor out of a binomial average.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_mul (n : ℕ) (p c : ℝ) (g : ℕ → ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun k => c * g k) =
    c * PhyslibColdAtoms.Scattering.BellLaw.binMean n p g
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_add`

The mean of a sum is the sum of the means.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_add (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun k => f k + g k) =
    PhyslibColdAtoms.Scattering.BellLaw.binMean n p f +
      PhyslibColdAtoms.Scattering.BellLaw.binMean n p g
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_linear`

Linearity in the statistic for any two coefficients.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_linear (n : ℕ) (q a b : ℝ) (g f : ℕ → ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n q fun k => a * g k + b * f k) =
    a * PhyslibColdAtoms.Scattering.BellLaw.binMean n q g +
      b * PhyslibColdAtoms.Scattering.BellLaw.binMean n q f
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_pow`

The probability generating function, valid also when t is zero.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_pow (n : ℕ) (p t : ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun k => t ^ k) = (1 - p + p * t) ^ n
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_compl`

Complement an indicator under the same probability.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_compl (n : ℕ) (q : ℝ) (g : ℕ → ℝ) :
  (PhyslibColdAtoms.Scattering.BellLaw.binMean n q fun k => 1 - g k) =
    1 - PhyslibColdAtoms.Scattering.BellLaw.binMean n q g
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMass_reflect`

Exchanging successes and failures also complements the probability.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMass_reflect (n : ℕ) (q : ℝ) {k : ℕ} (hk : k ≤ n) :
  PhyslibColdAtoms.Scattering.BellLaw.binMass n (1 - q) k =
    PhyslibColdAtoms.Scattering.BellLaw.binMass n q (n - k)
```

Hypotheses:

- `hk : k ≤ n`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_reflect`

The number of failures has the binomial law with complementary parameter.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_reflect (n : ℕ) (q : ℝ) (g : ℕ → ℝ) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n (1 - q) g =
    PhyslibColdAtoms.Scattering.BellLaw.binMean n q fun k => g (n - k)
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_succ`

Separate off one draw, leaving n independent draws in each branch.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_succ (n : ℕ) (q : ℝ) (g : ℕ → ℝ) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean (n + 1) q g =
    (1 - q) * PhyslibColdAtoms.Scattering.BellLaw.binMean n q g +
      q * PhyslibColdAtoms.Scattering.BellLaw.binMean n q fun k => g (k + 1)
```

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_mono_param`

Increasing the probability of success raises the mean of any
increasing statistic. In particular this controls every upper tail.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_mono_param (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
  (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q) {g : ℕ → ℝ} (hg : Monotone g) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n p g ≤
    PhyslibColdAtoms.Scattering.BellLaw.binMean n q g
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hq : q ∈ Set.Icc 0 1`
- `hpq : p ≤ q`
- `hg : Monotone g`

### `PhyslibColdAtoms.Scattering.BellLaw.binMean_anti_param`

A decreasing statistic, such as the indicator of a lower tail,
has a decreasing expectation in the binomial parameter.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.binMean_anti_param (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
  (hq : q ∈ Set.Icc 0 1) (hpq : p ≤ q) {g : ℕ → ℝ} (hg : Antitone g) :
  PhyslibColdAtoms.Scattering.BellLaw.binMean n q g ≤
    PhyslibColdAtoms.Scattering.BellLaw.binMean n p g
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hq : q ∈ Set.Icc 0 1`
- `hpq : p ≤ q`
- `hg : Antitone g`
