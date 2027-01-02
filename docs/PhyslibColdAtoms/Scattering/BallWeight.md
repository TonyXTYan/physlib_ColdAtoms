# The fraction of a packet in two transverse balls

Module `PhyslibColdAtoms.Scattering.BallWeight`, source [`PhyslibColdAtoms/Scattering/BallWeight.lean`](../../../PhyslibColdAtoms/Scattering/BallWeight.lean).

## Overview

For the radial shell beam the two reflected balls have equal weight. A
perturbation of the incoming packet can reduce the weight in either ball.
As they are disjoint, the sum of their squared errors is bounded by the
squared error of the whole state. This gives a lower bound on the fraction
of the perturbed packet that lies in their union.

## Key results

* `branchWeight_union` identifies the weight with the integral on the union
  of two disjoint selections related by an orthogonal map.
* `transverse_weight` gives an absolute lower bound before normalisation.
* `transverse_fraction` gives a selected fraction of at least `1/2300`.

## Hypotheses

A unit hard sphere, a nominal incoming packet `shellInput` and an absolute
input error of at most `1/2000` in its normalisation. At the time considered
the first ball must hold weight at least `1/56000` for the nominal packet.
The fraction concerns the momentum distribution before detection. A physical
preparation rate requires a source and a selection model.

### `PhyslibColdAtoms.Scattering.branchWeight_union`

For disjoint selections, the branch weight equals the weight of their union.

```lean
theorem PhyslibColdAtoms.Scattering.branchWeight_union {A : Set PhyslibColdAtoms.Scattering.Space3}
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (hA : MeasurableSet A) (hd : Disjoint A (⇑T '' A))
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  (PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict A) ↑↑x fun k =>
      ↑↑x (T k)) =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in A ∪ ⇑T '' A, ‖↑↑x k‖ ^ 2
```

Hypotheses:

- `hA : MeasurableSet A`
- `hd : Disjoint A (⇑T '' A)`

### `PhyslibColdAtoms.Scattering.transverse_weight`

The selected weight stays above a positive threshold under a small perturbation, even if the two
balls no longer have equal weight.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_weight (t : ℝ)
  (hn :
    1 / 56000 ≤
      ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion,
        ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
              k‖ ^
          2)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  1 / 33400 ≤
    PhyslibColdAtoms.Scattering.branchWeight
      (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
      ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)
```

Hypotheses:

- `hn : 1 / 56000 ≤ ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion, ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput) k‖ ^ 2`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000`

### `PhyslibColdAtoms.Scattering.transverse_fraction`

The selected fraction survives a small perturbation, even if the two
balls no longer have equal weight.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_fraction (t : ℝ)
  (hn :
    1 / 56000 ≤
      ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion,
        ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput)
              k‖ ^
          2)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  ‖x‖ ^ 2 / 2300 ≤
    PhyslibColdAtoms.Scattering.branchWeight
      (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
      ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)
```

Hypotheses:

- `hn : 1 / 56000 ≤ ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.transverseRegion, ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput) k‖ ^ 2`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000`
