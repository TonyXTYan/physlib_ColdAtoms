# Joint and one-sided weights from the local flight error

Module `PhyslibColdAtoms.Scattering.ShortBudget`, source [`PhyslibColdAtoms/Scattering/ShortBudget.lean`](../../../PhyslibColdAtoms/Scattering/ShortBudget.lean).

## Overview

The two input rungs of the nominal and shifted selections all lie
in the same slab. A bound on the squared discrepancy there suffices
for joint weight, the phase-sensitive mismatch and the weight passing
just one filter. For a flight cost of at most 8 × 10⁻⁶ per unit nominal
volume the joint weight is at least 1.904 times that volume. The total
weight of the state is at most 0.0681, so the admitted fraction reaches
27.95 times the nominal volume.

## Key results

* `StripDesign.weights_of_allowance` accepts any certified local cost.
* `StripDesign.tuned_weights` allows three independent positive parameters
  in the estimates for joint weight, mismatch and one-sided weight.
* `StripDesign.short_weights` specialises these bounds to fixed parameters.
* `StripDesign.shortDefect` and `StripDesign.shortSingle` give bounds
  relative to joint weight.
* `StripDesign.shortBudget` supplies the admission and discrepancy
  hypotheses for one allowed half total momentum.

## Hypotheses

Both masses and the hard-sphere radius are one. The relative input
lies within 10⁻⁹ in L² of the radial shell, the local shifts satisfy
the design's tolerances, and both filters preserve coherence between
the paired inputs. The relative estimates require the stated bound
on flight cost. There is no further lower cut on time.

### `PhyslibColdAtoms.Scattering.StripDesign.shortDefect`

Squared amplitude mismatch relative to joint weight, combining
flight and preparation error with the mean squared reference mismatch.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortDefect (D : PhyslibColdAtoms.Scattering.StripDesign) :
  ℝ
```

Definition:

```lean
def shortDefect : ℝ :=
  (10 * flightCost D.width D.share +
    1.25 * (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2)) / 1.904
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortSingle`

Combined weight passing just one filter relative to joint weight.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortSingle (D : PhyslibColdAtoms.Scattering.StripDesign) :
  ℝ
```

Definition:

```lean
def shortSingle : ℝ := (0.0124 + 62 * flightCost D.width D.share) / 1.904
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortFloor_eq`

The short-flight admission floor expressed in units of label volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shortFloor_eq
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.shortFloor = 27.95 * MeasureTheory.volume.real D.selection.labels
```

### `PhyslibColdAtoms.Scattering.StripDesign.weights_of_allowance`

For any certified local error allowance the joint weight, discrepancy
and the one-sided weight obey absolute bounds in units of first-input
volume V. The cost x is the upper bound on the local squared error per
unit volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.weights_of_allowance
  (D : PhyslibColdAtoms.Scattering.StripDesign) {s : PhyslibColdAtoms.Scattering.Space3}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (J : D.Allowance) (hs : D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) {a b c : ℝ} (ha : 0 < a)
  (hb : 0 < b) (hc : 0 < c) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement D.time g;
  have V := MeasureTheory.volume.real D.selection.labels;
  have x := J.cost;
  (2 * (a / (a + 1)) * 0.959 * 0.997 - a * x) * V ≤
      PhyslibColdAtoms.Scattering.pairedWeight (D.selection.joint s) y ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in D.selection.joint s,
          PhyslibColdAtoms.Scattering.kickDefect y k ≤
        (2 * (1 + b) * x + (1 + 1 / b) * (D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2)) * V ∧
      D.selection.singleWeight s y ≤ (12e-3 * (1 + 1 / c) + 2 * (c + 1) * x) * V
```

Hypotheses:

- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `ha : 0 < a`
- `hb : 0 < b`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.StripDesign.tuned_weights`

At every allowed time the joint weight, the integrated discrepancy
and the one-sided weight obey absolute bounds in units of first-input
volume V. The cost x is the upper bound on the local squared error per
unit volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.tuned_weights (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : D.Allowed s) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement D.time g;
  have V := MeasureTheory.volume.real D.selection.labels;
  have x := PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share;
  (2 * (a / (a + 1)) * 0.959 * 0.997 - a * x) * V ≤
      PhyslibColdAtoms.Scattering.pairedWeight (D.selection.joint s) y ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in D.selection.joint s,
          PhyslibColdAtoms.Scattering.kickDefect y k ≤
        (2 * (1 + b) * x + (1 + 1 / b) * (D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2)) * V ∧
      D.selection.singleWeight s y ≤ (12e-3 * (1 + 1 / c) + 2 * (c + 1) * x) * V
```

Hypotheses:

- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `ha : 0 < a`
- `hb : 0 < b`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.StripDesign.short_weights`

The fixed parameters 500, 4 and 30 give the short-flight estimates.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_weights (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : D.Allowed s) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement D.time g;
  have V := MeasureTheory.volume.real D.selection.labels;
  have x := PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share;
  (2 * (500 / 501) * 0.959 * 0.997 - 500 * x) * V ≤
      PhyslibColdAtoms.Scattering.pairedWeight (D.selection.joint s) y ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3) in D.selection.joint s,
          PhyslibColdAtoms.Scattering.kickDefect y k ≤
        (10 * x + 1.25 * (D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2)) * V ∧
      D.selection.singleWeight s y ≤ (124e-4 + 62 * x) * V
```

Hypotheses:

- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.shortBudget`

A local error bound of 8 × 10⁻⁶ per unit first-input volume suffices
for the joint fraction floor and both relative weight bounds.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shortBudget (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6)
  (hs : D.Allowed s) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  D.selection.Budget s (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) D.shortFloor
    D.shortDefect D.shortSingle
```

Hypotheses:

- `he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6`
- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
