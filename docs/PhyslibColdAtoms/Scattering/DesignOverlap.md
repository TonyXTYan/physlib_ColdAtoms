# Opposite local shifts for a variable strip design

Module `PhyslibColdAtoms.Scattering.DesignOverlap`, source [`PhyslibColdAtoms/Scattering/DesignOverlap.lean`](../../../PhyslibColdAtoms/Scattering/DesignOverlap.lean).

## Overview

A half total momentum can use one thousandth of each half-width of
a strip. In the sheared coordinate this allowance is proportional
to the phase half-width and inversely proportional to flight time.
If both local filters accept, they must agree on the turn. Each
strip still contains a box passing both tests with 99.9% of each
linear dimension, and hence at least 99.7% of its original volume.

## Key results

* `StripDesign.Allowed` describes the half total momenta covered by the design.
* `StripDesign.overlap` gives the joint geometry and retained volume
  needed in the bounds on accepted weight and one-sided detections.

## Hypotheses

The masses are equal. The filters are fixed before the settings are
drawn. Their opposite shifts express laboratory tests in the same
relative momentum coordinate. The estimates are geometric and impose
no uniformity assumption on the distribution of half total momenta.

### `PhyslibColdAtoms.Scattering.StripDesign.Allowed`

The permitted half total momentum s uses at most one thousandth of
each half-width. The corresponding full shear bound is 0.004h/t.

```lean
structure PhyslibColdAtoms.Scattering.StripDesign.Allowed (D : PhyslibColdAtoms.Scattering.StripDesign)
  (s : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
structure Allowed (s : Space3) : Prop where
  /-- Difference of the first two components along the sheared axis. -/
  shear : |s 0 - s 1| ≤ 0.002 * D.width / D.time
  /-- Second laboratory component. -/
  second : |s 1| ≤ 1 / 10 ^ 5
  /-- Third laboratory component. -/
  third : |s 2| ≤ 1 / 10 ^ 5
```

### `PhyslibColdAtoms.Scattering.StripDesign.Allowed.neg`

The half momentum with opposite sign obeys the same bounds.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Allowed.neg {s : PhyslibColdAtoms.Scattering.Space3}
  {D : PhyslibColdAtoms.Scattering.StripDesign} (hs : D.Allowed s) : D.Allowed (-s)
```

Hypotheses:

- `hs : D.Allowed s`

### `PhyslibColdAtoms.Scattering.StripDesign.shear_pos`

The allowance for the sheared component is strictly positive.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shear_pos (D : PhyslibColdAtoms.Scattering.StripDesign) :
  0 < 2e-3 * D.width / D.time
```

### `PhyslibColdAtoms.Scattering.StripDesign.shear_le`

The sheared allowance is at most either transverse allowance.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shear_le (D : PhyslibColdAtoms.Scattering.StripDesign) :
  2e-3 * D.width / D.time ≤ 1 / 10 ^ 5
```

### `PhyslibColdAtoms.Scattering.StripDesign.allowed_zero`

Zero total momentum meets the requirements of every design.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.allowed_zero (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.Allowed 0
```

### `PhyslibColdAtoms.Scattering.StripDesign.joint_volume`

A common inner box survives in every strip.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.joint_volume (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} (hs : D.Allowed s) :
  0.999 ^ 3 * MeasureTheory.volume.real D.selection.labels ≤
    MeasureTheory.volume.real (D.selection.joint s)
```

Hypotheses:

- `hs : D.Allowed s`

### `PhyslibColdAtoms.Scattering.StripDesign.overlap`

The two local filters jointly retain at least 99.7% of the label
volume, and their joint labels obey the nominal phase condition.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.overlap (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} (hs : D.Allowed s) : D.selection.Overlap s
```

Hypotheses:

- `hs : D.Allowed s`
