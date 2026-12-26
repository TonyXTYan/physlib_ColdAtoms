# A pair measurement on opposite momentum half-spaces

Module `PhyslibColdAtoms.Scattering.OppositeMomenta`, source [`PhyslibColdAtoms/Scattering/OppositeMomenta.lean`](../../../PhyslibColdAtoms/Scattering/OppositeMomenta.lean).

## Overview

Take the two alternatives `K` and `-K` for each relative momentum with positive first
component. They belong to disjoint half-spaces. The separating plane has zero volume,
so each pair is counted once. The magnitudes of the momenta can range over an interval.

## Key results

* `integral_opposite` combines an integral over the two branches into one over all momenta.
* `opposite_weight` shows that the preparation weight is the full squared norm.
* `opposite_distance` relates the errors of both branches to the distance from an even packet.

## Hypotheses

One pair of distinguishable atoms, fixed total momentum and square-integrable relative
amplitudes. The ideal analysers mix each momentum with its opposite. They leave the
absolute value of every momentum component unresolved.

### `PhyslibColdAtoms.Scattering.positiveHalf`

Relative momenta on the positive side of the first coordinate plane.

```lean
def PhyslibColdAtoms.Scattering.positiveHalf : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def positiveHalf : Set Space3 := {x | 0 < x 0}
```

### `PhyslibColdAtoms.Scattering.halfVolume`

The two alternatives are labelled by volume on a single half-space.

```lean
def PhyslibColdAtoms.Scattering.halfVolume : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def halfVolume : Measure Space3 := volume.restrict positiveHalf
```

### `PhyslibColdAtoms.Scattering.oppositeTrialS`

A fixed choice of four phases, with 85% detection efficiency and a missing atom
assigned `+1`. The alternatives at each unresolved label are `K` and `-K`.

```lean
def PhyslibColdAtoms.Scattering.oppositeTrialS (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
noncomputable def oppositeTrialS (x : SquareIntegrable) : ℝ :=
  packetTrialS halfVolume x (fun k => x (-k)) (17 / 20) 0
```

### `PhyslibColdAtoms.Scattering.integral_opposite`

The two opposite branches account for the full integral, including all radii.

```lean
theorem PhyslibColdAtoms.Scattering.integral_opposite {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3), g k + g (-k) ∂PhyslibColdAtoms.Scattering.halfVolume =
    ∫ (k : PhyslibColdAtoms.Scattering.Space3), g k
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.memLp_opposite`

The two opposite amplitudes are square integrable on the labels used in the measurement.

```lean
theorem PhyslibColdAtoms.Scattering.memLp_opposite (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  MeasureTheory.MemLp (fun k => ↑↑x k) 2 PhyslibColdAtoms.Scattering.halfVolume ∧
    MeasureTheory.MemLp (fun k => ↑↑x (-k)) 2 PhyslibColdAtoms.Scattering.halfVolume
```

### `PhyslibColdAtoms.Scattering.opposite_weight`

No part of the pair weight is discarded at the boundary or outside the two branches.

```lean
theorem PhyslibColdAtoms.Scattering.opposite_weight (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  (PhyslibColdAtoms.Scattering.branchWeight PhyslibColdAtoms.Scattering.halfVolume ↑↑x fun k =>
      ↑↑x (-k)) =
    ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.opposite_distance`

For an even target, combining the two branch errors gives exactly the
squared norm of the error of the full relative momentum packet.

```lean
theorem PhyslibColdAtoms.Scattering.opposite_distance (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {f : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
  (he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), f (-k) = f k) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3),
      ‖↑↑x k - f k‖ ^ 2 + ‖↑↑x (-k) - f k‖ ^ 2 ∂PhyslibColdAtoms.Scattering.halfVolume =
    ‖x - MeasureTheory.MemLp.toLp f hf‖ ^ 2
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`
- `he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), f (-k) = f k`

### `PhyslibColdAtoms.Scattering.half_weight_even`

Each half of an even packet carries exactly half of the squared norm.

```lean
theorem PhyslibColdAtoms.Scattering.half_weight_even {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
  (he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), f (-k) = f k) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3), ‖f k‖ ^ 2 ∂PhyslibColdAtoms.Scattering.halfVolume =
    ‖MeasureTheory.MemLp.toLp f hf‖ ^ 2 / 2
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`
- `he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), f (-k) = f k`

### `PhyslibColdAtoms.Scattering.oppositeTrialS_gt_two`

A relative error of at most `1/7` from an even target leaves a violation at
85% efficiency. The estimate includes all pairs with a missing detection.

```lean
theorem PhyslibColdAtoms.Scattering.oppositeTrialS_gt_two (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {f : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
  (he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), f (-k) = f k)
  (hp : 0 < ‖MeasureTheory.MemLp.toLp f hf‖)
  (hx : ‖x - MeasureTheory.MemLp.toLp f hf‖ ≤ ‖MeasureTheory.MemLp.toLp f hf‖ / 7) :
  (0 <
      PhyslibColdAtoms.Scattering.branchWeight PhyslibColdAtoms.Scattering.halfVolume ↑↑x fun k =>
        ↑↑x (-k)) ∧
    2 < PhyslibColdAtoms.Scattering.oppositeTrialS x
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`
- `he : ∀ (k : PhyslibColdAtoms.Scattering.Space3), f (-k) = f k`
- `hp : 0 < ‖MeasureTheory.MemLp.toLp f hf‖`
- `hx : ‖x - MeasureTheory.MemLp.toLp f hf‖ ≤ ‖MeasureTheory.MemLp.toLp f hf‖ / 7`
