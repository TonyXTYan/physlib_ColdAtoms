# A fixed strip with a width tolerance

Module `PhyslibColdAtoms.Scattering.WidthTolerance`, source [`PhyslibColdAtoms/Scattering/WidthTolerance.lean`](../../../PhyslibColdAtoms/Scattering/WidthTolerance.lean).

## Overview

At least 96% coverage forces exactly one strip. Its physical shear
width is between 0.000012 and 0.0000125. The allowed shear in total
momentum scales with that width. A common source box works over the
whole range. Writing the phase half-width as a function of the flight
time leaves both the physical selection and the box unchanged.

## Key results

* `StripDesign.wide_geometry` gives the strip count, physical width
  and shear allowance in terms of coverage.
* `StripDesign.wide_allowed` gives a common source box.
* `StripDesign.retime_filter` keeps that selection and the source
  fixed over the entire interval.
* `StripDesign.wide_budget` gives uniform weight estimates for
  each allowed shift and time.

## Hypotheses

One centred strip, time from 1000 to 2000, fixed physical width
covering at least 96% of the detuning interval and the transverse
widths 0.02. Unit sphere and masses, ℏ = 1 and relative input within
10⁻⁹ in L² of the correlated shell. Keep all of the initial error.

### `PhyslibColdAtoms.Scattering.StripDesign.wide_geometry`

A wide design has just one strip. Both its physical width and the
allowable shear in total momentum scale linearly with coverage.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.wide_geometry (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share) :
  D.radius = 0 ∧ 4 * D.width / D.time = D.share / 80000 ∧ D.tolerance = D.share / 80000000
```

Hypotheses:

- `hu : 0.96 ≤ D.share`

### `PhyslibColdAtoms.Scattering.StripDesign.wide_allowed`

Sufficient bounds on the total momentum, common to all widths
from 96% up to full coverage.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.wide_allowed (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share) {s : PhyslibColdAtoms.Scattering.Space3}
  (hx : |(2 • s).ofLp 0 - (2 • s).ofLp 1| ≤ 12e-9) (hy : |(2 • s).ofLp 1| ≤ 2 / 10 ^ 5)
  (hz : |(2 • s).ofLp 2| ≤ 2 / 10 ^ 5) : D.Allowed s
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `hx : |(2 • s).ofLp 0 - (2 • s).ofLp 1| ≤ 12e-9`
- `hy : |(2 • s).ofLp 1| ≤ 2 / 10 ^ 5`
- `hz : |(2 • s).ofLp 2| ≤ 2 / 10 ^ 5`

### `PhyslibColdAtoms.Scattering.StripDesign.retime`

The one-strip design with the same coverage at a given time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.retime (D : PhyslibColdAtoms.Scattering.StripDesign) {t : ℝ}
  (ht : t ∈ Set.Icc 1000 2000) : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def retime : StripDesign where
  time := t
  width := t * D.share / 320000
  radius := 0
  positive := by
    have hp : 0 < t := by linarith only [ht.1]
    exact div_pos (mul_pos hp D.share_pos) (by norm_num)
  narrow := by
    have : 0 ≤ t := by linarith only [ht.1]
    linarith only [ht.2, mul_le_mul_of_nonneg_left D.share_le this]
  fits := by
    have : 0 ≤ t := by linarith only [ht.1]
    rw [Nat.cast_zero, mul_zero, zero_add]
    linarith only [mul_le_mul_of_nonneg_left D.share_le this]
```

### `PhyslibColdAtoms.Scattering.StripDesign.retime_share`

The change of time preserves the first-input volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.retime_share (D : PhyslibColdAtoms.Scattering.StripDesign)
  {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) : (D.retime ht).share = D.share
```

Hypotheses:

- `ht : t ∈ Set.Icc 1000 2000`

### `PhyslibColdAtoms.Scattering.StripDesign.retime_filter`

Retiming a wide filter changes neither the physical selection nor
the set of admissible source shifts.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.retime_filter (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share) {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) :
  (D.retime ht).selection = D.selection ∧
    ∀ (s : PhyslibColdAtoms.Scattering.Space3), (D.retime ht).Allowed s ↔ D.Allowed s
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `ht : t ∈ Set.Icc 1000 2000`

### `PhyslibColdAtoms.Scattering.StripDesign.wide_budget`

Each admissible shift has a uniform error budget through the time
interval. The joint fraction floor scales with the physical width.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.wide_budget (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share) {t : ℝ} (ht : t ∈ Set.Icc 1000 2000)
  {s : PhyslibColdAtoms.Scattering.Space3} (hs : D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  D.selection.Budget s (PhyslibColdAtoms.Scattering.sphereMeasurement t g) (140359e-12 * D.share)
    83e-7 631e-5
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `ht : t ∈ Set.Icc 1000 2000`
- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
