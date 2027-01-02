# Gaussian position resolution in a Hanbury Brown and Twiss measurement

Module `PhyslibColdAtoms.Correlations.GaussianResolution`, source [`PhyslibColdAtoms/Correlations/GaussianResolution.lean`](../../../PhyslibColdAtoms/Correlations/GaussianResolution.lean).

## Overview

Two independent position measurements have Gaussian errors with root mean square widths
`σ` and `τ`. On a line, the ideal correlation has a peak or dip proportional to
`exp(-(x-y)²/L²)`. Averaging this factor over the two position responses replaces `L²`
by `L² + 2σ² + 2τ²` and multiplies the height or depth by `L / √(L² + 2σ² + 2τ²)`.
The factor of two on each variance comes from writing the ideal peak without a two
in the denominator of the exponent.

## Key results

* `integral_gaussianResponse`, `variance_gaussianResponse` give the normalisation and
  the mean square error of one response.
* `gaussian_hbt_two` gives the average with different resolutions.
* `gaussian_hbt` gives the width `√(L² + 4σ²)` and the contrast for equal resolutions.

## Hypotheses

The widths are positive. Each response acts independently on the full real line.
Applying the average directly to a normalised correlation assumes a constant density
over the response. For a varying density one must average the coincidence rate and
the two single rates before forming their ratio.

### `PhyslibColdAtoms.Correlations.gaussianResponse`

Gaussian position density with centre `μ` and root mean square error `σ > 0`.

```lean
def PhyslibColdAtoms.Correlations.gaussianResponse (σ μ x : ℝ) : ℝ
```

Definition:

```lean
def gaussianResponse (σ μ x : ℝ) : ℝ :=
  (√(π * (2 * σ ^ 2)))⁻¹ * exp (-(2 * σ ^ 2)⁻¹ * (x - μ) ^ 2)
```

### `PhyslibColdAtoms.Correlations.gaussianResponse_nonneg`

The response assigns nonnegative weight to every position.

```lean
theorem PhyslibColdAtoms.Correlations.gaussianResponse_nonneg (σ μ x : ℝ) :
  0 ≤ PhyslibColdAtoms.Correlations.gaussianResponse σ μ x
```

### `PhyslibColdAtoms.Correlations.continuous_gaussianResponse`

The response varies continuously with position.

```lean
theorem PhyslibColdAtoms.Correlations.continuous_gaussianResponse (σ μ : ℝ) :
  Continuous (PhyslibColdAtoms.Correlations.gaussianResponse σ μ)
```

### `PhyslibColdAtoms.Correlations.integrable_gaussianResponse`

The total weight is finite for every positive resolution.

```lean
theorem PhyslibColdAtoms.Correlations.integrable_gaussianResponse {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
  MeasureTheory.Integrable (PhyslibColdAtoms.Correlations.gaussianResponse σ μ) MeasureTheory.volume
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.integral_gaussianResponse`

Each response has total mass one.

```lean
theorem PhyslibColdAtoms.Correlations.integral_gaussianResponse {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
  ∫ (x : ℝ), PhyslibColdAtoms.Correlations.gaussianResponse σ μ x = 1
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.variance_gaussianResponse`

The mean square error is the variance parameter `σ²`.

```lean
theorem PhyslibColdAtoms.Correlations.variance_gaussianResponse {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
  ∫ (x : ℝ), (x - μ) ^ 2 * PhyslibColdAtoms.Correlations.gaussianResponse σ μ x = σ ^ 2
```

Hypotheses:

- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.gaussian_hbt_one`

The effect of one detector. Here `w` is the squared length in the exponent.

```lean
theorem PhyslibColdAtoms.Correlations.gaussian_hbt_one {σ w : ℝ} (hw : 0 < w) (hσ : 0 < σ) (a b : ℝ) :
  ∫ (x : ℝ), PhyslibColdAtoms.Correlations.gaussianResponse σ a x * Real.exp (-((x - b) ^ 2 / w)) =
    √w / √(w + 2 * σ ^ 2) * Real.exp (-((a - b) ^ 2 / (w + 2 * σ ^ 2)))
```

Hypotheses:

- `hw : 0 < w`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.gaussian_hbt_two`

**Independent Gaussian responses**. The squared lengths contributed by the two
position errors add, even if the two detectors have different resolutions.

```lean
theorem PhyslibColdAtoms.Correlations.gaussian_hbt_two {σ τ L : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hτ : 0 < τ)
  (a b : ℝ) :
  ∫ (x : ℝ),
      PhyslibColdAtoms.Correlations.gaussianResponse σ a x *
        ∫ (y : ℝ),
          PhyslibColdAtoms.Correlations.gaussianResponse τ b y * Real.exp (-((x - y) ^ 2 / L ^ 2)) =
    L / √(L ^ 2 + 2 * σ ^ 2 + 2 * τ ^ 2) *
      Real.exp (-((a - b) ^ 2 / (L ^ 2 + 2 * σ ^ 2 + 2 * τ ^ 2)))
```

Hypotheses:

- `hL : 0 < L`
- `hσ : 0 < σ`
- `hτ : 0 < τ`

### `PhyslibColdAtoms.Correlations.gaussian_hbt`

**Equal resolutions** broaden the Gaussian peak or dip to `√(L²+4σ²)`.

```lean
theorem PhyslibColdAtoms.Correlations.gaussian_hbt {σ L : ℝ} (hL : 0 < L) (hσ : 0 < σ) (a b : ℝ) :
  ∫ (x : ℝ),
      PhyslibColdAtoms.Correlations.gaussianResponse σ a x *
        ∫ (y : ℝ),
          PhyslibColdAtoms.Correlations.gaussianResponse σ b y * Real.exp (-((x - y) ^ 2 / L ^ 2)) =
    L / √(L ^ 2 + 4 * σ ^ 2) * Real.exp (-((a - b) ^ 2 / (L ^ 2 + 4 * σ ^ 2)))
```

Hypotheses:

- `hL : 0 < L`
- `hσ : 0 < σ`
