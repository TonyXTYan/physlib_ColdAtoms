# A uniform moving source for every strip design

Module `PhyslibColdAtoms.Scattering.DesignSource`, source [`PhyslibColdAtoms/Scattering/DesignSource.lean`](../../../PhyslibColdAtoms/Scattering/DesignSource.lean).

## Overview

Use the whole box of allowed half total momenta. The two transverse
tolerances are fixed. The allowed difference of the first two total
momentum components scales as the phase half-width divided by flight
time. The uniform source has nonzero variance even in that narrow
direction. The probability of the original box can be read directly
from the ratio of the two shear bounds.

## Key results

* `StripDesign.allowed_iff_total` expresses the tolerance in total momentum.
* `StripDesign.source_allowed` supplies the almost-sure support condition.
* `StripDesign.source_mean` and `StripDesign.source_variance` show that
  the source is centred and has three-dimensional spread.
* `StripDesign.source_boostBox` measures the part of the enlarged source
  inside the original box.
* `StripDesign.baseline_source` recovers the original moving source exactly.

## Hypotheses

These statements describe a uniform classical mixture of equal-mass
pairs. The support and moment calculations concern the centre-of-mass
motion. They impose no production rate and make no assumptions about
measurement outcomes.

### `PhyslibColdAtoms.Scattering.StripDesign.allowed_iff_total`

The physical total momentum P = 2s obeys symmetric bounds in
the three sheared coordinates.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.allowed_iff_total
  (D : PhyslibColdAtoms.Scattering.StripDesign) {s : PhyslibColdAtoms.Scattering.Space3} :
  D.Allowed s ↔
    |(2 • s).ofLp 0 - (2 • s).ofLp 1| ≤ D.tolerance ∧
      |(2 • s).ofLp 1| ≤ 2 / 10 ^ 5 ∧ |(2 • s).ofLp 2| ≤ 2 / 10 ^ 5
```

### `PhyslibColdAtoms.Scattering.StripDesign.allowed_iff_mem`

The box used to draw a half total momentum is exactly the set
required by the local-filter overlap argument.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.allowed_iff_mem
  (D : PhyslibColdAtoms.Scattering.StripDesign) {s : PhyslibColdAtoms.Scattering.Space3} :
  D.Allowed s ↔ s ∈ PhyslibColdAtoms.Scattering.momentumBox (2e-3 * D.width / D.time)
```

### `PhyslibColdAtoms.Scattering.StripDesign.allowed_volume`

The admissible source volume relative to that of the original box.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.allowed_volume
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  MeasureTheory.volume.real {s | D.Allowed s} =
    10 ^ 11 * D.width / D.time * MeasureTheory.volume.real PhyslibColdAtoms.Scattering.boostBox
```

### `PhyslibColdAtoms.Scattering.StripDesign.source`

Uniform law on the full admissible box of half total momenta.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.source (D : PhyslibColdAtoms.Scattering.StripDesign) :
  MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def source : Measure Space3 := uniformBox (0.002 * D.width / D.time)
```

### `PhyslibColdAtoms.Scattering.StripDesign.instIsProbabilityMeasureSpace3Source`

Every design gives a positive finite box, so its source has unit mass.

```lean
instance PhyslibColdAtoms.Scattering.StripDesign.instIsProbabilityMeasureSpace3Source
  (D : PhyslibColdAtoms.Scattering.StripDesign) : MeasureTheory.IsProbabilityMeasure D.source
```

### `PhyslibColdAtoms.Scattering.StripDesign.source_allowed`

The source meets the local-filter bounds almost surely.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.source_allowed
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂D.source, D.Allowed s
```

### `PhyslibColdAtoms.Scattering.StripDesign.source_mean`

The actual total momentum is centred in every direction.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.source_mean (D : PhyslibColdAtoms.Scattering.StripDesign)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (s : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.totalComponent v s ∂D.source =
    0
```

### `PhyslibColdAtoms.Scattering.StripDesign.source_variance`

The actual total momentum has nonzero variance in every nonzero
direction, including the direction of the kick.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.source_variance
  (D : PhyslibColdAtoms.Scattering.StripDesign) {v : PhyslibColdAtoms.Scattering.Space3}
  (hv : v ≠ 0) :
  0 < ProbabilityTheory.variance (PhyslibColdAtoms.Scattering.totalComponent v) D.source
```

Hypotheses:

- `hv : v ≠ 0`

### `PhyslibColdAtoms.Scattering.StripDesign.source_boostBox`

For a design containing the original box, its uniform source assigns
that box exactly the reciprocal of the volume gain.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.source_boostBox
  (D : PhyslibColdAtoms.Scattering.StripDesign) (h : 2 / 10 ^ 14 ≤ 2e-3 * D.width / D.time) :
  D.source.real PhyslibColdAtoms.Scattering.boostBox = D.time / (10 ^ 11 * D.width)
```

Hypotheses:

- `h : 2 / 10 ^ 14 ≤ 2e-3 * D.width / D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.baseline_eligible`

The original 901 strips have enough label volume for the same
absolute perturbation allowance as the optimised family.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.baseline_eligible :
  PhyslibColdAtoms.Scattering.StripDesign.baseline.Eligible
```

### `PhyslibColdAtoms.Scattering.StripDesign.baseline_source`

At the baseline the enlarged family gives precisely the original
uniform law of half total momenta.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.baseline_source :
  PhyslibColdAtoms.Scattering.StripDesign.baseline.source = PhyslibColdAtoms.Scattering.boxSource
```
