# Dyson's lemma along one ray

Module `PhyslibColdAtoms.DiluteGas.DysonRay`, source [`PhyslibColdAtoms/DiluteGas/DysonRay.lean`](../../../PhyslibColdAtoms/DiluteGas/DysonRay.lean).

## Overview

Two atoms repel each other by a potential that may be very strong, or a hard core. A wave `f` along a
ray from the other atom pays for the repulsion in one of two ways: it is large where the potential is,
or it bends away and has kinetic energy. This file proves that the price is at least `a |f(R)|²`, with
the scattering length `a`, for **every** wave and at every distance `R` beyond the range:

  `a |f(R)|² ≤ ∫₀ᴿ r² (|f'|² + U |f|²) dr`,  `U = mV/ħ²`.

The zero-energy wave of the pair reaches this bound as `R → ∞`.

## Key results

* `IsRadialWave.integral_mul_slope` : integration by parts against the slope of the zero-energy wave.
* `ShortRange.dyson_ray` : the inequality above.

## References

* F. J. Dyson, Phys. Rev. 106, 20 (1957), lemma 1.
* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998), lemma 1.

### `PhyslibColdAtoms.Scattering.absolutelyContinuousOnInterval_of_hasDerivAt`

A function with a continuous derivative on an interval is absolutely continuous there.

```lean
theorem PhyslibColdAtoms.Scattering.absolutelyContinuousOnInterval_of_hasDerivAt {A A' : ℝ → ℝ} {a b : ℝ}
  (hab : a ≤ b) (hA : ∀ r ∈ Set.Icc a b, HasDerivAt A (A' r) r)
  (hA' : ContinuousOn A' (Set.Icc a b)) : AbsolutelyContinuousOnInterval A a b
```

Hypotheses:

- `hab : a ≤ b`
- `hA : ∀ r ∈ Set.Icc a b, HasDerivAt A (A' r) r`
- `hA' : ContinuousOn A' (Set.Icc a b)`

### `PhyslibColdAtoms.Scattering.IsRadialWave.integral_mul_slope`

Integration by parts against the slope of a radial wave, whose own derivative `W u` may jump.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.integral_mul_slope {W u p : ℝ → ℝ} {M : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {A A' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (hA : ∀ r ∈ Set.Icc a b, HasDerivAt A (A' r) r) (hA' : ContinuousOn A' (Set.Icc a b)) :
  ∫ (s : ℝ) in a..b, A s * (W s * u s) + A' s * p s = A b * p b - A a * p a
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hab : a ≤ b`
- `hA : ∀ r ∈ Set.Icc a b, HasDerivAt A (A' r) r`
- `hA' : ContinuousOn A' (Set.Icc a b)`

### `PhyslibColdAtoms.Scattering.ShortRange.u_pos`

Outside the core the zero-energy wave of a repulsive potential is positive.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_pos (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core < r) : 0 < S.u 0 r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core < r`

### `PhyslibColdAtoms.Scattering.ShortRange.u_le_mul_p`

`r u'(r) ≥ u(r)`: the pair wave `u/r` grows with the distance.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.u_le_mul_p (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core ≤ r) : S.u 0 r ≤ r * S.p 0 r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`

### `PhyslibColdAtoms.Scattering.ShortRange.dyson_between`

**Dyson's lemma between two radii**, with the term that is left at the inner one.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.dyson_between (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {f f' : ℝ → ℂ} (hf : ∀ (r : ℝ), HasDerivAt f (f' r) r)
  (hf' : Continuous f') {c R : ℝ} (hc : S.core < c) (hcR : c ≤ R) (hR : S.range ≤ R) :
  S.scatteringLength * ‖f R‖ ^ 2 ≤
    (∫ (r : ℝ) in c..R, r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2)) +
      c * (c * S.p 0 c - S.u 0 c) / S.u 0 c * ‖f c‖ ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hf : ∀ (r : ℝ), HasDerivAt f (f' r) r`
- `hf' : Continuous f'`
- `hc : S.core < c`
- `hcR : c ≤ R`
- `hR : S.range ≤ R`

### `PhyslibColdAtoms.Scattering.ShortRange.dyson_ray`

**Dyson's lemma along a ray.** For a repulsive potential, with or without a hard core, every wave
`f` that vanishes in the core has `a |f(R)|² ≤ ∫₀ᴿ r² (|f'|² + U |f|²) dr` at each `R` beyond the
range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.dyson_ray (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {f f' : ℝ → ℂ} (hf : ∀ (r : ℝ), HasDerivAt f (f' r) r)
  (hf' : Continuous f') (hfc : ∀ (r : ℝ), 0 ≤ r → r < S.core → f r = 0) {R : ℝ} (hR : S.range ≤ R)
  (hcR : S.core < R) :
  S.scatteringLength * ‖f R‖ ^ 2 ≤ ∫ (r : ℝ) in 0..R, r ^ 2 * (‖f' r‖ ^ 2 + S.U r * ‖f r‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hf : ∀ (r : ℝ), HasDerivAt f (f' r) r`
- `hf' : Continuous f'`
- `hfc : ∀ (r : ℝ), 0 ≤ r → r < S.core → f r = 0`
- `hR : S.range ≤ R`
- `hcR : S.core < R`
