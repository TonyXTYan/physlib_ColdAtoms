# Optimal phase widths for two all-pair guarantees

Module `PhyslibColdAtoms.Scattering.OptimalStrips`, source [`PhyslibColdAtoms/Scattering/OptimalStrips.lean`](../../../PhyslibColdAtoms/Scattering/OptimalStrips.lean).

## Overview

Once the count and flight time are chosen for maximum coverage, the
excess is proportional to h z/(100π + h), where z is the margin at
width h. For the product test, maximise h z²/((100π + h) v), with v
the second moment allowance. Each derivative has the sign of a
strictly decreasing polynomial on the search interval. Opposite signs
at rational endpoints locate the unique maximum without sampling a grid.

## Key results

* `StripDesign.evidenceWidth_mem` and `StripDesign.excessWidth_mem`
  enclose the optimal half-widths in radians.
* `StripDesign.rate_max` maximises the product test's guaranteed exponent.
* `StripDesign.excess_max` maximises the guaranteed CHSH excess.

## Hypotheses

All comparisons use the two quadratic bounds in `DesignGains`. They
range over every flight time from 10⁸ onwards. A physical
conclusion from either bound also needs the source and detection
hypotheses. No optimality of the physical response or among other
statistical tests is asserted.

### `PhyslibColdAtoms.Scattering.StripDesign.excessWidth`

Phase half-width maximising the guaranteed all-pair CHSH excess.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.excessWidth : ℝ
```

Definition:

```lean
def excessWidth : ℝ := excess_root.choose
```

### `PhyslibColdAtoms.Scattering.StripDesign.evidenceWidth`

Phase half-width minimising the sufficient count before rounding.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.evidenceWidth : ℝ
```

Definition:

```lean
def evidenceWidth : ℝ := rate_root.choose
```

### `PhyslibColdAtoms.Scattering.StripDesign.excessWidth_mem`

Rational enclosure of the width for largest excess, in radians.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.excessWidth_mem :
  PhyslibColdAtoms.Scattering.StripDesign.excessWidth ∈
    Set.Icc 0.215688278758938256 0.215688278758938257
```

### `PhyslibColdAtoms.Scattering.StripDesign.evidenceWidth_mem`

Rational enclosure of the width for the shortest test, in radians.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.evidenceWidth_mem :
  PhyslibColdAtoms.Scattering.StripDesign.evidenceWidth ∈
    Set.Icc 0.154221774791694087 0.154221774791694088
```

### `PhyslibColdAtoms.Scattering.StripDesign.bestExcess`

The 101-strip design with the largest certified excess.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.bestExcess : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def bestExcess : StripDesign := packed excessWidth excess_range.1 excess_range.2
```

### `PhyslibColdAtoms.Scattering.StripDesign.bestEvidence`

The 101-strip design with the shortest certified test.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.bestEvidence : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def bestEvidence : StripDesign := packed evidenceWidth evidence_range.1 evidence_range.2
```

### `PhyslibColdAtoms.Scattering.StripDesign.excess_strict`

The guarantee on S − 2 has only one maximising design.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.excess_strict (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) (hne : D ≠ PhyslibColdAtoms.Scattering.StripDesign.bestExcess) :
  D.excess < PhyslibColdAtoms.Scattering.StripDesign.bestExcess.excess
```

Hypotheses:

- `ht : 100000000 ≤ D.time`
- `hne : D ≠ PhyslibColdAtoms.Scattering.StripDesign.bestExcess`

### `PhyslibColdAtoms.Scattering.StripDesign.rate_strict`

The product-test exponent has only one maximising design.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rate_strict (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) (hne : D ≠ PhyslibColdAtoms.Scattering.StripDesign.bestEvidence) :
  D.rate < PhyslibColdAtoms.Scattering.StripDesign.bestEvidence.rate
```

Hypotheses:

- `ht : 100000000 ≤ D.time`
- `hne : D ≠ PhyslibColdAtoms.Scattering.StripDesign.bestEvidence`

### `PhyslibColdAtoms.Scattering.StripDesign.excess_max`

The guaranteed all-pair excess is largest at width about 0.21569.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.excess_max (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) : D.excess ≤ PhyslibColdAtoms.Scattering.StripDesign.bestExcess.excess
```

Hypotheses:

- `ht : 100000000 ≤ D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.rate_max`

The sufficient sample size is smallest at width about 0.15422.
This comparison is before rounding up to a whole number of pairs.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rate_max (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) : D.rate ≤ PhyslibColdAtoms.Scattering.StripDesign.bestEvidence.rate
```

Hypotheses:

- `ht : 100000000 ≤ D.time`
