# Disjoint images of a slab containing both momentum inputs

Module `PhyslibColdAtoms.Scattering.StripRotations`, source [`PhyslibColdAtoms/Scattering/StripRotations.lean`](../../../PhyslibColdAtoms/Scattering/StripRotations.lean).

## Overview

Use the sum and difference of the first two momentum components. The
difference is close to either a quarter or minus a quarter. Its very
small tolerance permits 25,000 disjoint angular positions in the first
coordinate plane. Reflecting the positions through the origin gives
another 25,000. The argument uses half the angle between two positions
so that a single tangent controls the displacement of both coordinates.

## Key results

* `measurableSet_shearSlab` permits integration over the two bands.
* `shearSlab_disjoint` gives 50,000 disjoint isometric images, including
  the boundaries, for use with a rotationally invariant error estimate.

## Hypotheses

The difference of the first two components has absolute value within
0.0000063 of 1/4, and their sum is between 0.229 and 0.271. The third
component is unrestricted. This is a geometric result. Applications
to probabilities require a separate invariance argument.

### `PhyslibColdAtoms.Scattering.shearSlab`

A common enclosure for the two inputs, symmetric under interchange
of the first and second momentum components.

```lean
def PhyslibColdAtoms.Scattering.shearSlab : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def shearSlab : Set Space3 :=
  {k | |(|k 0 - k 1|) - 1 / 4| ≤ 0.0000063 ∧
    0.229 ≤ k 0 + k 1 ∧ k 0 + k 1 ≤ 0.271}
```

### `PhyslibColdAtoms.Scattering.measurableSet_shearSlab`

Both closed bands together form a measurable set.

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_shearSlab :
  MeasurableSet PhyslibColdAtoms.Scattering.shearSlab
```

### `PhyslibColdAtoms.Scattering.shearSlab_disjoint`

The two bands together admit 50,000 pairwise disjoint isometric
images. The same map acts on both bands in each copy.

```lean
theorem PhyslibColdAtoms.Scattering.shearSlab_disjoint :
  ∃ U,
    Pairwise fun i j =>
      Disjoint (⇑(U i) '' PhyslibColdAtoms.Scattering.shearSlab)
        (⇑(U j) '' PhyslibColdAtoms.Scattering.shearSlab)
```
