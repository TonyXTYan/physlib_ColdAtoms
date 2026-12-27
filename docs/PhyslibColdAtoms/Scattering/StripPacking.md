# How many strips fit best at a fixed phase width?

Module `PhyslibColdAtoms.Scattering.StripPacking`, source [`PhyslibColdAtoms/Scattering/StripPacking.lean`](../../../PhyslibColdAtoms/Scattering/StripPacking.lean).

## Overview

At width h, a radius M needs time at least 320000(2πM + h).
Up to radius 49, the earliest flight time already suffices. From
radius 50 onwards the best possible ratio of count to time decreases
with M. The first 101-strip flight beats the 99-strip flight for
coverage, but gives up a little momentum tolerance.

## Key results

* `StripDesign.density_le` bounds coverage for every real time and
  every natural radius. `StripDesign.density_eq_iff` locates equality.
* `StripDesign.dominated` reduces the simultaneous comparison of
  coverage and momentum tolerance to two choices at each width.
* `StripDesign.widest` achieves the maximum absolute shear tolerance.

## Hypotheses

Time is at least 10⁸. All turns from −M through M use the same phase
half-width h in (0, 0.3], with the full outer edge inside the detuning
range. The comparison is geometric and independent of the source.

### `PhyslibColdAtoms.Scattering.StripDesign.packingTime`

Earliest flight at which 101 strips fit, including the outer edges.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.packingTime (h : ℝ) : ℝ
```

Definition:

```lean
def packingTime (h : ℝ) : ℝ := 320000 * (100 * Real.pi + h)
```

### `PhyslibColdAtoms.Scattering.StripDesign.packed`

The first 101-strip design uses the entire detuning allowance.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.packed (h : ℝ) (hl : 0 < h) (hu : h ≤ 0.3) :
  PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def packed (h : ℝ) (hl : 0 < h) (hu : h ≤ 0.3) : StripDesign where
  time := packingTime h
  width := h
  radius := 50
  positive := hl
  narrow := hu
  fits := by unfold packingTime; push_cast; linarith
```

### `PhyslibColdAtoms.Scattering.StripDesign.earliest`

The shortest flight in the long-time comparison admits 99 strips at every width.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.earliest (h : ℝ) (hl : 0 < h) (hu : h ≤ 0.3) :
  PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def earliest (h : ℝ) (hl : 0 < h) (hu : h ≤ 0.3) : StripDesign where
  time := 100000000
  width := h
  radius := 49
  positive := hl
  narrow := hu
  fits := by push_cast; linarith only [hu, Real.pi_lt_d4]
```

### `PhyslibColdAtoms.Scattering.StripDesign.widest`

At the widest setting the earliest flight retains 99 strips.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.widest : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def widest : StripDesign := earliest 0.3 (by norm_num) le_rfl
```

### `PhyslibColdAtoms.Scattering.StripDesign.density_le`

At fixed phase width the 101-strip choice maximises label volume
over all permitted flight times and integer turn ranges.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.density_le (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) :
  D.density ≤ (PhyslibColdAtoms.Scattering.StripDesign.packed D.width ⋯ ⋯).density
```

Hypotheses:

- `ht : 100000000 ≤ D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.density_eq_iff`

The optimum in time and count at a fixed width is unique.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.density_eq_iff (D : PhyslibColdAtoms.Scattering.StripDesign)
  (htime : 100000000 ≤ D.time) :
  D.density = (PhyslibColdAtoms.Scattering.StripDesign.packed D.width ⋯ ⋯).density ↔
    D.radius = 50 ∧ D.time = PhyslibColdAtoms.Scattering.StripDesign.packingTime D.width
```

Hypotheses:

- `htime : 100000000 ≤ D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.dominated`

For every design, one of the 99- and 101-strip designs at the
same width is at least as good for both coverage and shear tolerance.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.dominated (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) :
  have A := PhyslibColdAtoms.Scattering.StripDesign.earliest D.width ⋯ ⋯;
  have B := PhyslibColdAtoms.Scattering.StripDesign.packed D.width ⋯ ⋯;
  D.density ≤ A.density ∧ D.tolerance ≤ A.tolerance ∨
    D.density ≤ B.density ∧ D.tolerance ≤ B.tolerance
```

Hypotheses:

- `ht : 100000000 ≤ D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.tolerance_le`

No long-flight design in this family allows more than 1.2 × 10⁻¹¹ for
the absolute difference of the first two total momentum components.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.tolerance_le (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) :
  D.tolerance ≤ PhyslibColdAtoms.Scattering.StripDesign.widest.tolerance ∧
    PhyslibColdAtoms.Scattering.StripDesign.widest.tolerance = 12 / 10 ^ 12
```

Hypotheses:

- `ht : 100000000 ≤ D.time`
