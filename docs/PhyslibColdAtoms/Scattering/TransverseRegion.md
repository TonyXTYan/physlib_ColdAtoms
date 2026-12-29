# A transverse momentum selection for the shell beam

Module `PhyslibColdAtoms.Scattering.TransverseRegion`, source [`PhyslibColdAtoms/Scattering/TransverseRegion.lean`](../../../PhyslibColdAtoms/Scattering/TransverseRegion.lean).

## Overview

A ball of radius `1/32` about the point `(1/4, 0, 0)` lies near the peak of
the incident shell. Reflection in the plane `x = y` maps it to a disjoint
ball of the same volume. The incident amplitude is invariant under reflection.

## Key results

* `transverseRegion_disjoint` separates the two selections in momentum space.
* `shellBeam_transverse_weight_strong` bounds the weight of the first ball
  below by `1/12500`.

## Hypotheses

The weight uses the explicit radial amplitude `shellBeam` and three-dimensional
Lebesgue measure, before normalisation.

### `PhyslibColdAtoms.Scattering.transverseRegion`

A small ball on the transverse axis at the peak of the incident beam.

```lean
def PhyslibColdAtoms.Scattering.transverseRegion : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def transverseRegion : Set Space3 :=
  Metric.ball ((1 / 4 : ℝ) • (haloAxis 0 : Space3)) (1 / 32)
```

### `PhyslibColdAtoms.Scattering.measurableSet_transverseRegion`

The selected ball is measurable.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_transverseRegion :
  MeasurableSet PhyslibColdAtoms.Scattering.transverseRegion
```

### `PhyslibColdAtoms.Scattering.volume_transverseRegion_lt_top`

The selected ball has finite volume.

```lean
theorem PhyslibColdAtoms.Scattering.volume_transverseRegion_lt_top :
  MeasureTheory.volume PhyslibColdAtoms.Scattering.transverseRegion < ⊤
```

### `PhyslibColdAtoms.Scattering.transverseRegion_image`

Swapping the transverse axes takes the selection to the corresponding ball
about the second axis.

```lean
theorem PhyslibColdAtoms.Scattering.transverseRegion_image :
  ⇑PhyslibColdAtoms.Scattering.swapTransverse '' PhyslibColdAtoms.Scattering.transverseRegion =
    Metric.ball ((1 / 4) • ↑(PhyslibColdAtoms.Scattering.haloAxis 1)) (1 / 32)
```

### `PhyslibColdAtoms.Scattering.transverseRegion_disjoint`

The ball and its reflected image are disjoint.

```lean
theorem PhyslibColdAtoms.Scattering.transverseRegion_disjoint :
  Disjoint PhyslibColdAtoms.Scattering.transverseRegion
    (⇑PhyslibColdAtoms.Scattering.swapTransverse '' PhyslibColdAtoms.Scattering.transverseRegion)
```

### `PhyslibColdAtoms.Scattering.shellBeam_transverse`

The radial amplitude is unchanged by the transverse reflection.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_transverse (K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.shellBeam (PhyslibColdAtoms.Scattering.swapTransverse K) =
    PhyslibColdAtoms.Scattering.shellBeam K
```

### `PhyslibColdAtoms.Scattering.shellBeam_transverse_weight_strong`

On the selected ball the amplitude is at least `(15/16)³`.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_transverse_weight_strong :
  1 / 12500 ≤
    ∫ (K : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion,
      ‖PhyslibColdAtoms.Scattering.shellBeam K‖ ^ 2
```
