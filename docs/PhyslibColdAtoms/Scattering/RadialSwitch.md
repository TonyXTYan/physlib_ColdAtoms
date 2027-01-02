# A radial cutoff with explicit derivative bounds

Module `PhyslibColdAtoms.Scattering.RadialSwitch`, source [`PhyslibColdAtoms/Scattering/RadialSwitch.lean`](../../../PhyslibColdAtoms/Scattering/RadialSwitch.lean).

## Overview

Apply a smooth switch to the squared distance from the origin, rescaled so
that the radii `a` and `b` correspond to the two ends of the switch. The
squared distance is smooth even at the origin. In three dimensions its
Laplacian is six, and its squared gradient is four times the squared radius.

## Key results

* `radialSwitch_near` and `radialSwitch_far` give the values inside and outside
  the transition region.
* `norm_fderiv_radialSwitch_le` bounds each coordinate derivative.
* `norm_laplacian_radialSwitch_le` bounds the Laplacian without a supremum.

## Hypotheses

The inner and outer radii satisfy `0 < a < b`. The function is real valued,
embedded in the complex numbers to multiply wave functions.

### `PhyslibColdAtoms.Scattering.radialSwitch`

Smooth cutoff which rises from zero at radius `a` to one at radius `b`.

```lean
def PhyslibColdAtoms.Scattering.radialSwitch {a b : ℝ} (_ha : 0 < a) (_hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def radialSwitch {a b : ℝ} (_ha : 0 < a) (_hab : a < b) (x : Space3) : ℂ :=
  smoothSwitch (radialParameter a b x)
```

### `PhyslibColdAtoms.Scattering.smooth_radialSwitch`

The switch is smooth even at the centre because it depends on the squared radius.

```lean
theorem PhyslibColdAtoms.Scattering.smooth_radialSwitch {a b : ℝ} (ha : 0 < a) (hab : a < b) :
  ContDiff ℝ (↑⊤) (PhyslibColdAtoms.Scattering.radialSwitch ha hab)
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.radialSwitch_near`

The switch vanishes on the closed inner ball.

```lean
theorem PhyslibColdAtoms.Scattering.radialSwitch_near {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : ‖x‖ ≤ a) :
  PhyslibColdAtoms.Scattering.radialSwitch ha hab x = 0
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hx : ‖x‖ ≤ a`

### `PhyslibColdAtoms.Scattering.radialSwitch_far`

Outside the outer ball the wave is unmodified.

```lean
theorem PhyslibColdAtoms.Scattering.radialSwitch_far {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : b ≤ ‖x‖) :
  PhyslibColdAtoms.Scattering.radialSwitch ha hab x = 1
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hx : b ≤ ‖x‖`

### `PhyslibColdAtoms.Scattering.norm_radialSwitch_le`

The cutoff cannot increase the amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.norm_radialSwitch_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) : ‖PhyslibColdAtoms.Scattering.radialSwitch ha hab x‖ ≤ 1
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.norm_one_sub_radialSwitch_le`

The discarded part is no larger than the initial amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.norm_one_sub_radialSwitch_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  ‖1 - PhyslibColdAtoms.Scattering.radialSwitch ha hab x‖ ≤ 1
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.fderiv_radialSwitch_far`

Coordinate derivatives vanish at and beyond the outer radius.

```lean
theorem PhyslibColdAtoms.Scattering.fderiv_radialSwitch_far {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : b ≤ ‖x‖) (i : Fin 3) :
  (fderiv ℝ (PhyslibColdAtoms.Scattering.radialSwitch ha hab) x)
      (PhyslibColdAtoms.Scattering.axis i) =
    0
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hx : b ≤ ‖x‖`

### `PhyslibColdAtoms.Scattering.laplacian_radialSwitch_far`

The Laplacian vanishes at and beyond the outer radius.

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_radialSwitch_far {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : b ≤ ‖x‖) :
  Laplacian.laplacian (PhyslibColdAtoms.Scattering.radialSwitch ha hab) x = 0
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hx : b ≤ ‖x‖`

### `PhyslibColdAtoms.Scattering.norm_fderiv_radialSwitch_le`

A bound on each coordinate derivative at every point in space.

```lean
theorem PhyslibColdAtoms.Scattering.norm_fderiv_radialSwitch_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) (i : Fin 3) :
  ‖(fderiv ℝ (PhyslibColdAtoms.Scattering.radialSwitch ha hab) x)
        (PhyslibColdAtoms.Scattering.axis i)‖ ≤
    2 * (3 / (b ^ 2 - a ^ 2)) * ‖x‖
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.norm_laplacian_radialSwitch_le`

The squared coordinate contributions sum to the squared radius.

```lean
theorem PhyslibColdAtoms.Scattering.norm_laplacian_radialSwitch_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  ‖Laplacian.laplacian (PhyslibColdAtoms.Scattering.radialSwitch ha hab) x‖ ≤
    4 * (3 / (b ^ 2 - a ^ 2)) ^ 2 * ‖x‖ ^ 2 + 6 * (3 / (b ^ 2 - a ^ 2))
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
