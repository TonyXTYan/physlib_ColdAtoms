# Geometric limits without a lower bound on flight time

Module `PhyslibColdAtoms.Scattering.StripLimits`, source [`PhyslibColdAtoms/Scattering/StripLimits.lean`](../../../PhyslibColdAtoms/Scattering/StripLimits.lean).

## Overview

Measure the occupied volume relative to one strip filling the entire
detuning interval. Every allowed design occupies at most that volume.
Adding side strips reduces the possible share to at most 15%. The
largest absolute tolerance for total momentum and the greatest possible
share occur at the same edge of the single-strip family.

The nominal labels and both of the shifted laboratory selections, each
including its translated partner, stay in a common slab with 50,000
disjoint isometric images. This permits one estimate of the radial
flight error on all of the relevant inputs.

## Key results

* `StripDesign.volume_share` relates the share to the first-input volume.
* `StripDesign.share_multi` bounds the share for any nonzero turn radius.
* `StripDesign.share_eq_iff` and `StripDesign.tolerance_eq_iff` identify
  equality at the detuning edge of one strip.
* `StripDesign.slab` and `StripDesign.slab_nominal` enclose both rungs.

## Hypotheses

All selected turns lie in the pulse detuning interval and the residual
phase half-width is positive and at most 0.3 radians. The local shifts
obey the design's half total momentum bounds. No lower time cut beyond
the detuning condition is imposed here.

### `PhyslibColdAtoms.Scattering.StripDesign.share`

Fraction occupied by the first-input strips in the entire detuning
interval, with transverse widths held fixed.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.share (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def share : ℝ := 320000 * D.width * (2 * (D.radius : ℝ) + 1) / D.time
```

### `PhyslibColdAtoms.Scattering.StripDesign.volume_share`

The full first-input detuning interval has volume 5 × 10⁻⁹.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.volume_share (D : PhyslibColdAtoms.Scattering.StripDesign) :
  MeasureTheory.volume.real D.selection.labels = 5 / 10 ^ 9 * D.share
```

### `PhyslibColdAtoms.Scattering.StripDesign.share_pos`

A positive phase width gives a positive share even for one strip.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.share_pos (D : PhyslibColdAtoms.Scattering.StripDesign) :
  0 < D.share
```

### `PhyslibColdAtoms.Scattering.StripDesign.share_multi`

If any side strips are admitted, gaps between turns keep at least
85% of the full detuning interval empty.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.share_multi (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hr : D.radius ≠ 0) : D.share ≤ 0.15
```

Hypotheses:

- `hr : D.radius ≠ 0`

### `PhyslibColdAtoms.Scattering.StripDesign.share_le`

No design exceeds the full first-input volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.share_le (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.share ≤ 1
```

### `PhyslibColdAtoms.Scattering.StripDesign.share_eq_iff`

Full coverage requires and suffices for a single strip whose edge
reaches the detuning limit.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.share_eq_iff (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.share = 1 ↔ D.radius = 0 ∧ D.time = 320000 * D.width
```

### `PhyslibColdAtoms.Scattering.StripDesign.tolerance_cap`

The shear of the total momentum cannot be allowed more than
1.25 × 10⁻⁸ within this family of local filters.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.tolerance_cap
  (D : PhyslibColdAtoms.Scattering.StripDesign) : D.tolerance ≤ 1 / 80000000
```

### `PhyslibColdAtoms.Scattering.StripDesign.tolerance_eq_iff`

The widest total momentum tolerance is attained precisely by
the single strips filling the detuning interval.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.tolerance_eq_iff
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.tolerance = 1 / 80000000 ↔ D.radius = 0 ∧ D.time = 320000 * D.width
```

### `PhyslibColdAtoms.Scattering.StripDesign.slab`

Both input rungs admitted by at least one station lie in the
same pair of bands, uniformly over the allowed momentum shifts.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.slab (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} (hs : D.Allowed s) :
  PhyslibColdAtoms.Scattering.pairedRegion (D.selection.eitherSide s) ⊆
    PhyslibColdAtoms.Scattering.shearSlab
```

Hypotheses:

- `hs : D.Allowed s`

### `PhyslibColdAtoms.Scattering.StripDesign.slab_nominal`

Both nominal input rungs satisfy the same enclosure.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.slab_nominal (D : PhyslibColdAtoms.Scattering.StripDesign) :
  PhyslibColdAtoms.Scattering.pairedRegion D.selection.labels ⊆
    PhyslibColdAtoms.Scattering.shearSlab
```
