# Local momentum filters at nonzero total momentum

Module `PhyslibColdAtoms.Scattering.BoostedWindows`, source [`PhyslibColdAtoms/Scattering/BoostedWindows.lean`](../../../PhyslibColdAtoms/Scattering/BoostedWindows.lean).

## Overview

Write the two incident momenta as `k + s` and `-(k - s)`. The total
momentum is `2s`. Each station applies the original filter in its own
laboratory coordinates, reversing the sign at the second station.
The two tests can now disagree. They still give the same answer on
both branches of a given ladder at each individual station.

## Key results

* `KickSelection.local_rungs` identifies the local decision on every
  rung, including the translated partner.
* `KickSelection.local_filter` pulls the union of both laboratory windows
  back to the union in relative coordinates.
* `KickSelection.Overlap.solo_volume` bounds the remaining volume
  accepted by just one station.

## Hypotheses

Equal masses and the same fixed opposite kicks as for the stationary
pair. The half total momentum obeys three bounds in sheared coordinates.
These are geometric volume estimates. The probability estimates also
need the scattered state.

### `PhyslibColdAtoms.Scattering.SmallBoost`

Each half of the total momentum uses at most one thousandth of
each half-width of a strip in the sheared coordinates.

```lean
structure PhyslibColdAtoms.Scattering.SmallBoost (s : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
structure SmallBoost (s : Space3) : Prop where
  /-- Component along the kick, before division by √2. -/
  shear : |s 0 - s 1| ≤ 2 / 10 ^ 14
  /-- Second laboratory coordinate. -/
  second : |s 1| ≤ 1 / 10 ^ 5
  /-- Third laboratory coordinate. -/
  third : |s 2| ≤ 1 / 10 ^ 5
```

### `PhyslibColdAtoms.Scattering.SmallBoost.neg`

The bounds are the same at the other station.

```lean
theorem PhyslibColdAtoms.Scattering.SmallBoost.neg {s : PhyslibColdAtoms.Scattering.Space3}
  (hs : PhyslibColdAtoms.Scattering.SmallBoost s) : PhyslibColdAtoms.Scattering.SmallBoost (-s)
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`

### `PhyslibColdAtoms.Scattering.KickSelection.localLabels`

First labels accepted locally, expressed in relative coordinates.
The test itself only uses the measured local momentum.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.localLabels
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) :
  Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def localLabels : Set Space3 := (fun k => k + s) ⁻¹' S.labels
```

### `PhyslibColdAtoms.Scattering.KickSelection.joint`

Both stations accept.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.joint (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def joint : Set Space3 := S.localLabels s ∩ S.localLabels (-s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.solo`

The station with shift s accepts and the other rejects.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.solo (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def solo : Set Space3 := S.localLabels s \ S.localLabels (-s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.eitherSide`

At least one station accepts.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.eitherSide (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def eitherSide : Set Space3 := S.localLabels s ∪ S.localLabels (-s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_localLabels`

Local admission is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_localLabels
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) :
  MeasurableSet (S.localLabels s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_joint`

Joint admission is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_joint
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) :
  MeasurableSet (S.joint s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_solo`

Admission on one side alone is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_solo
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) :
  MeasurableSet (S.solo s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_eitherSide`

The union of the local tests is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_eitherSide
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) :
  MeasurableSet (S.eitherSide s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.local_filter`

The actual laboratory filter on both inputs pulls back to the
two relative windows with the same shift.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.local_filter
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s k : PhyslibColdAtoms.Scattering.Space3) :
  k + s ∈ PhyslibColdAtoms.Scattering.pairedRegion S.labels ↔
    k ∈ PhyslibColdAtoms.Scattering.pairedRegion (S.localLabels s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.Overlap`

The geometric facts needed for the weight estimates.

```lean
structure PhyslibColdAtoms.Scattering.KickSelection.Overlap (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
structure Overlap : Prop where
  /-- Every accepted relative label is in the same transverse ball. -/
  inside : S.eitherSide s ⊆ transverseRegion
  /-- Joint admission preserves the reference phase condition. -/
  nominal : S.joint s ⊆ S.labels
  /-- Lower bound on the shared label volume. -/
  volume_le : 0.997 * volume.real S.labels ≤ volume.real (S.joint s)
```

### `PhyslibColdAtoms.Scattering.KickSelection.Overlap.neg`

Swapping stations preserves joint admission and the enclosing ball.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.Overlap.neg
  {S : PhyslibColdAtoms.Scattering.KickSelection} {s : PhyslibColdAtoms.Scattering.Space3}
  (h : S.Overlap s) : S.Overlap (-s)
```

Hypotheses:

- `h : S.Overlap s`

### `PhyslibColdAtoms.Scattering.KickSelection.local_rungs`

On a ladder seen by either station a local filter either accepts
rungs zero and one together or rejects every rung.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.local_rungs
  {S : PhyslibColdAtoms.Scattering.KickSelection} {s : PhyslibColdAtoms.Scattering.Space3}
  (h : S.Overlap s) {k : PhyslibColdAtoms.Scattering.Space3} (hk : k ∈ S.eitherSide s) (n : ℤ) :
  k + ↑n • PhyslibColdAtoms.Scattering.kickQ + s ∈
      PhyslibColdAtoms.Scattering.pairedRegion S.labels ↔
    k ∈ S.localLabels s ∧ (n = 0 ∨ n = 1)
```

Hypotheses:

- `h : S.Overlap s`
- `hk : k ∈ S.eitherSide s`

### `PhyslibColdAtoms.Scattering.KickSelection.Overlap.solo_volume`

The volume discarded at the opposite filter is at most 0.3%
of one nominal selection. This counts both faces in each coordinate.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.Overlap.solo_volume
  {S : PhyslibColdAtoms.Scattering.KickSelection} {s : PhyslibColdAtoms.Scattering.Space3}
  (h : S.Overlap s) :
  MeasureTheory.volume.real (S.solo s) ≤ 3e-3 * MeasureTheory.volume.real S.labels
```

Hypotheses:

- `h : S.Overlap s`
