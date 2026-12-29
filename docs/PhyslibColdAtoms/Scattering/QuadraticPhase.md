# A squared bound for a quadratic phase without a stationary point

Module `PhyslibColdAtoms.Scattering.QuadraticPhase`, source [`PhyslibColdAtoms/Scattering/QuadraticPhase.lean`](../../../PhyslibColdAtoms/Scattering/QuadraticPhase.lean).

## Overview

The phase `−tk² − sk` has speed `D = s + 2tk`. Two integrations by parts
replace the amplitude `A` by `H / D²`. There is an exact cancellation in
the square of `H`. With `m = 2t/D` and `W = A' − mA`, the difference
`H² − (A'')²` is the derivative of `−3mW²`. Its integral vanishes.
Cauchy–Schwarz now leaves only the integral of `D⁻⁴` and the squared
norm of the second derivative.

## Key results

* `quadraticPhase_bound` separates the packet curvature from the time
  and displacement of the measurement.

## Hypotheses

The real amplitude has two continuous derivatives. It and its first
derivative vanish at both ends of the interval. The speed is positive there
and throughout the interval.

### `PhyslibColdAtoms.Scattering.reversePhase`

A kinetic phase and a spatial phase travelling in the same direction in wave number.

```lean
def PhyslibColdAtoms.Scattering.reversePhase (s t k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def reversePhase (s t k : ℝ) : ℂ :=
  energyPhase 1 t k * Complex.exp (-((k * s : ℝ) : ℂ) * Complex.I)
```

### `PhyslibColdAtoms.Scattering.quadraticPhase_bound`

Two integrations by parts with no loss in the squared norm of the
numerator. The curvature can be computed before choosing `s` and `t`.

```lean
theorem PhyslibColdAtoms.Scattering.quadraticPhase_bound {a b s t : ℝ} (hab : a ≤ b)
  (hp : ∀ k ∈ Set.Icc a b, 0 < s + 2 * t * k) {A A' A'' : ℝ → ℝ}
  (hA : ∀ (k : ℝ), HasDerivAt A (A' k) k) (hA' : ∀ (k : ℝ), HasDerivAt A' (A'' k) k)
  (hc : Continuous A'') (ha : A a = 0) (hb : A b = 0) (ha' : A' a = 0) (hb' : A' b = 0) :
  ‖∫ (k : ℝ) in a..b, PhyslibColdAtoms.Scattering.reversePhase s t k * ↑(A k)‖ ^ 2 ≤
    (∫ (k : ℝ) in a..b, A'' k ^ 2) * ∫ (k : ℝ) in a..b, ((s + 2 * t * k)⁻¹ ^ 2) ^ 2
```

Hypotheses:

- `hab : a ≤ b`
- `hp : ∀ k ∈ Set.Icc a b, 0 < s + 2 * t * k`
- `hA : ∀ (k : ℝ), HasDerivAt A (A' k) k`
- `hA' : ∀ (k : ℝ), HasDerivAt A' (A'' k) k`
- `hc : Continuous A''`
- `ha : A a = 0`
- `hb : A b = 0`
- `ha' : A' a = 0`
- `hb' : A' b = 0`
