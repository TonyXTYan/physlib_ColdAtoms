# Joint optimum of the short-flight bounds

Module `PhyslibColdAtoms.Scattering.ShortOptimum`, source [`PhyslibColdAtoms/Scattering/ShortOptimum.lean`](../../../PhyslibColdAtoms/Scattering/ShortOptimum.lean).

## Overview

A single strip can fill the detuning interval. At full coverage the
phase penalty grows quadratically with the residual phase half-width h
and the flight penalty decreases as 1/h³. Their sum has a unique minimum
at h = 0.025. Reducing the coverage can lower the flight cost, but the
resulting gain in margin cannot compensate for the lost volume in either
the all-pair excess bound or the product test's rate bound.

## Key results

* `StripDesign.short` uses one strip at time 8000.
* `StripDesign.shortExcess_eq_iff` and `StripDesign.shortRate_eq_iff`
  identify the unique maximiser of each bound.
* `StripDesign.short_minimum_count` gives the least number of trials
  meeting this particular sufficient count rule across all designs.
* `StripDesign.short_count` checks that the optimum meets that rule.

## Hypotheses

The comparison covers symmetric collections of full turns with common
phase half-width in (0, 0.3] and the whole selection inside the pulse's
detuning interval. The rate comparison requires a nonnegative margin.
These are extrema of explicit analytic bounds. They impose no lower
limit on the number of trials needed by other tests. Applying the
bounds to a detector experiment requires the corresponding weight and
measurement estimates.

### `PhyslibColdAtoms.Scattering.StripDesign.short`

One strip filling the detuning interval, with phase half-width 0.025.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.short : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def short : StripDesign where
  time := 8000
  width := 0.025
  radius := 0
  positive := by norm_num
  narrow := by norm_num
  fits := by norm_num
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortMargin`

Analytic margin per seen pair, with the phase and flight costs deducted.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortMargin (D : PhyslibColdAtoms.Scattering.StripDesign) :
  ℝ
```

Definition:

```lean
def shortMargin : ℝ :=
  0.0736 - 1.4592 * D.width ^ 2 - 95 * flightCost D.width D.share
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortFloor`

Joint admission floor for the short-flight comparison.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortFloor (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def shortFloor : ℝ := (13975 / 10 ^ 11) * D.share
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortExcess`

All-pair excess bound obtained by multiplying the two factors.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortExcess (D : PhyslibColdAtoms.Scattering.StripDesign) :
  ℝ
```

Definition:

```lean
def shortExcess : ℝ := D.shortFloor * D.shortMargin
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortRate`

Rate in the sufficient trial inequality for the product test.
Its statistical use requires positive margin.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortRate (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def shortRate : ℝ := D.shortFloor * D.shortMargin ^ 2 / 0.371
```

### `PhyslibColdAtoms.Scattering.StripDesign.short_share`

The selected single strip covers the whole detuning interval.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_share :
  PhyslibColdAtoms.Scattering.StripDesign.short.share = 1
```

### `PhyslibColdAtoms.Scattering.StripDesign.short_margin`

Exact margin for the selected single strip.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_margin :
  PhyslibColdAtoms.Scattering.StripDesign.short.shortMargin = 72079031e-9
```

### `PhyslibColdAtoms.Scattering.StripDesign.short_count`

The optimum reaches the sufficient trial threshold at this count.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_count :
  1536 ≤ 784865843860 * PhyslibColdAtoms.Scattering.StripDesign.short.shortRate
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortExcess_le`

Across all allowed flight times, strip half-widths and turn counts,
the short single strip maximises this all-pair excess bound.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shortExcess_le
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.shortExcess ≤ PhyslibColdAtoms.Scattering.StripDesign.short.shortExcess
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortExcess_eq_iff`

No other design reaches the same excess bound.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shortExcess_eq_iff
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.shortExcess = PhyslibColdAtoms.Scattering.StripDesign.short.shortExcess ↔
    D = PhyslibColdAtoms.Scattering.StripDesign.short
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortRate_le`

For designs with a nonnegative margin, the same single strip
maximises the rate bound for the product test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shortRate_le (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hz : 0 ≤ D.shortMargin) : D.shortRate ≤ PhyslibColdAtoms.Scattering.StripDesign.short.shortRate
```

Hypotheses:

- `hz : 0 ≤ D.shortMargin`

### `PhyslibColdAtoms.Scattering.StripDesign.shortRate_eq_iff`

The optimum of the continuous rate bound is unique, even though
rounding up to whole trials may produce ties.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shortRate_eq_iff
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hz : 0 ≤ D.shortMargin) :
  D.shortRate = PhyslibColdAtoms.Scattering.StripDesign.short.shortRate ↔
    D = PhyslibColdAtoms.Scattering.StripDesign.short
```

Hypotheses:

- `hz : 0 ≤ D.shortMargin`

### `PhyslibColdAtoms.Scattering.StripDesign.short_minimum_count`

Any design with nonnegative margin meeting this sufficient count
rule requires at least 784,865,843,860 trials under that rule.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_minimum_count
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hz : 0 ≤ D.shortMargin) {n : ℕ}
  (hn : 1536 ≤ ↑n * D.shortRate) : 784865843860 ≤ n
```

Hypotheses:

- `hz : 0 ≤ D.shortMargin`
- `hn : 1536 ≤ ↑n * D.shortRate`
