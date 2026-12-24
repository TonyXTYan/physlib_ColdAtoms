# How fast an outgoing wave takes its final form

Module `PhyslibColdAtoms.Scattering.OutgoingRate`, source [`PhyslibColdAtoms/Scattering/OutgoingRate.lean`](../../../PhyslibColdAtoms/Scattering/OutgoingRate.lean).

## Overview

A radial wave `S'' + k²S = Q` with a source `|Q| ≤ M/r²` that ends as `f e^{ikr}` does so at the rate
`1/r`: `|S e^{-ikr} - f| ≤ M/(kr)`.

## Key results

* `norm_sub_le_of_ac` : a bound on the change of a complex function from a bound on its slope.
* `outgoing_rate` : **the rate**.

## Hypotheses

The slope of `S` is absolutely continuous and the equation holds almost everywhere, so that the
potential may jump.

### `PhyslibColdAtoms.Scattering.ac_of_hasDerivAt_complex`

A complex function with a continuous slope is absolutely continuous.

```lean
theorem PhyslibColdAtoms.Scattering.ac_of_hasDerivAt_complex {f f' : ℝ → ℂ} {a b : ℝ}
  (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Set.uIcc a b)) :
  AbsolutelyContinuousOnInterval f a b
```

Hypotheses:

- `hd : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x`
- `hc : ContinuousOn f' (Set.uIcc a b)`

### `PhyslibColdAtoms.Scattering.norm_sub_le_of_ac`

A bound on the change of a complex function from a bound on its slope.

```lean
theorem PhyslibColdAtoms.Scattering.norm_sub_le_of_ac {f f' : ℝ → ℂ} {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (hf : AbsolutelyContinuousOnInterval f a b) (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
  (hg' : ContinuousOn g' (Set.uIcc a b))
  (hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ ‖f' r‖ ≤ g' r) :
  ‖f b - f a‖ ≤ g b - g a
```

Hypotheses:

- `hab : a ≤ b`
- `hf : AbsolutelyContinuousOnInterval f a b`
- `hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x`
- `hg' : ContinuousOn g' (Set.uIcc a b)`
- `hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ ‖f' r‖ ≤ g' r`

### `PhyslibColdAtoms.Scattering.outgoing_rate`

**The rate**: a wave with a source `|Q| ≤ M/r²` that ends as `f e^{ikr}` is that close to it from
the distance `r` on.

```lean
theorem PhyslibColdAtoms.Scattering.outgoing_rate {S S' Q : ℝ → ℂ} {f : ℂ} {k M r₁ : ℝ} (hr₁ : 0 < r₁)
  (hS : ∀ (r : ℝ), r₁ ≤ r → HasDerivAt S (S' r) r)
  (hac : ∀ (b : ℝ), r₁ ≤ b → AbsolutelyContinuousOnInterval S' r₁ b)
  (hQ : ∀ᵐ (r : ℝ), r₁ < r → HasDerivAt S' (Q r - ↑k ^ 2 * S r) r ∧ ‖Q r‖ ≤ M / r ^ 2) (hk : 0 < k)
  (hf : Filter.Tendsto (fun r => S r * Complex.exp (-(Complex.I * ↑(k * r)))) Filter.atTop (nhds f))
  (h0 : Filter.Tendsto (fun r => S' r - Complex.I * ↑k * S r) Filter.atTop (nhds 0)) {r : ℝ}
  (hr : r₁ ≤ r) : ‖S r * Complex.exp (-(Complex.I * ↑(k * r))) - f‖ ≤ M / (k * r)
```

Hypotheses:

- `hr₁ : 0 < r₁`
- `hS : ∀ (r : ℝ), r₁ ≤ r → HasDerivAt S (S' r) r`
- `hac : ∀ (b : ℝ), r₁ ≤ b → AbsolutelyContinuousOnInterval S' r₁ b`
- `hQ : ∀ᵐ (r : ℝ), r₁ < r → HasDerivAt S' (Q r - ↑k ^ 2 * S r) r ∧ ‖Q r‖ ≤ M / r ^ 2`
- `hk : 0 < k`
- `hf : Filter.Tendsto (fun r => S r * Complex.exp (-(Complex.I * ↑(k * r)))) Filter.atTop (nhds f)`
- `h0 : Filter.Tendsto (fun r => S' r - Complex.I * ↑k * S r) Filter.atTop (nhds 0)`
- `hr : r₁ ≤ r`
