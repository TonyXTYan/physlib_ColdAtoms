# A downward contour shift for the radial shell

Module `PhyslibColdAtoms.Scattering.ShellRays`, source [`PhyslibColdAtoms/Scattering/ShellRays.lean`](../../../PhyslibColdAtoms/Scattering/ShellRays.lean).

## Overview

The integrand on the real band extends to an entire function. On each
vertical side the cubic zero of the shell polynomial contributes the
cube of the distance below the real axis. The kinetic phase produces
exponential decay there. Far below the band the horizontal integral
vanishes by a uniform exponential estimate.

## Key results

* `shellRay_real` identifies the real integrand and `shellRay_diff`
  gives complex differentiability everywhere.
* `shellRay_left` and `shellRay_right` bound the vertical sides.
* `shellRay_bottom` bounds the lower side uniformly in the wave number.

## Hypotheses

The displacement is at least 1 + r and the sine multiplier lies between
zero and one. The uniform horizontal estimate uses nonnegative r and
time at least 200. The analytic extension agrees with the polynomial
on the band, with no claim about the truncated packet outside it.

### `PhyslibColdAtoms.Scattering.shellRay`

Entire extension of the integrand in the radial error on the band.

```lean
def PhyslibColdAtoms.Scattering.shellRay (s t m : ℝ) (z : ℂ) : ℂ
```

Definition:

```lean
noncomputable def shellRay (s t m : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * ((t : ℂ) * z ^ 2 + s * z)) *
    (z * (64 * (z - 1 / 8) * (3 / 8 - z)) ^ 3 * Complex.sin (z * m))
```

### `PhyslibColdAtoms.Scattering.shellRay_real`

On the real axis the factorised cubic agrees with the shell polynomial.

```lean
theorem PhyslibColdAtoms.Scattering.shellRay_real (s t m x : ℝ) :
  PhyslibColdAtoms.Scattering.shellRay s t m ↑x =
    PhyslibColdAtoms.Scattering.reversePhase s t x *
      ↑(PhyslibColdAtoms.Scattering.beamBase x * Real.sin (x * m))
```

### `PhyslibColdAtoms.Scattering.shellRay_diff`

No poles are crossed by shifting the integral off the real band.

```lean
theorem PhyslibColdAtoms.Scattering.shellRay_diff (s t m : ℝ) :
  Differentiable ℂ (PhyslibColdAtoms.Scattering.shellRay s t m)
```

### `PhyslibColdAtoms.Scattering.shellRay_left`

At the left edge the cubic zero and the two factors of 1/8
leave a prefactor of 64.

```lean
theorem PhyslibColdAtoms.Scattering.shellRay_left {s t m r : ℝ} (hs : 1 + r ≤ s) (hm : m ∈ Set.Icc 0 1)
  (y : ℝ) (hy : 0 ≤ y) :
  ‖PhyslibColdAtoms.Scattering.shellRay s t m (1 / 8 - ↑y * Complex.I)‖ ≤
    64 * y ^ 3 * Real.exp (-(t / 4 + r - 28) * y)
```

Hypotheses:

- `hs : 1 + r ≤ s`
- `hm : m ∈ Set.Icc 0 1`
- `hy : 0 ≤ y`

### `PhyslibColdAtoms.Scattering.shellRay_right`

At the right edge the two factors of 3/8 increase the prefactor
to 576, while the faster phase improves the decay.

```lean
theorem PhyslibColdAtoms.Scattering.shellRay_right {s t m r : ℝ} (hs : 1 + r ≤ s) (hm : m ∈ Set.Icc 0 1)
  (y : ℝ) (hy : 0 ≤ y) :
  ‖PhyslibColdAtoms.Scattering.shellRay s t m (3 / 8 - ↑y * Complex.I)‖ ≤
    576 * y ^ 3 * Real.exp (-(3 * t / 4 + r - 18) * y)
```

Hypotheses:

- `hs : 1 + r ≤ s`
- `hm : m ∈ Set.Icc 0 1`
- `hy : 0 ≤ y`

### `PhyslibColdAtoms.Scattering.shellRay_bottom`

The lower horizontal side decays uniformly in the wave number,
so that sending it downwards removes its contribution.

```lean
theorem PhyslibColdAtoms.Scattering.shellRay_bottom {s t m r : ℝ} (hs : 1 + r ≤ s) (hm : m ∈ Set.Icc 0 1)
  (ht : 200 ≤ t) (hr : 0 ≤ r) (x : ℝ) (hx : x ∈ Set.Icc (1 / 8) (3 / 8)) (y : ℝ) (hy : 0 ≤ y) :
  ‖PhyslibColdAtoms.Scattering.shellRay s t m (↑x - ↑y * Complex.I)‖ ≤ Real.exp (-y)
```

Hypotheses:

- `hs : 1 + r ≤ s`
- `hm : m ∈ Set.Icc 0 1`
- `ht : 200 ≤ t`
- `hr : 0 ≤ r`
- `hx : x ∈ Set.Icc (1 / 8) (3 / 8)`
- `hy : 0 ≤ y`
