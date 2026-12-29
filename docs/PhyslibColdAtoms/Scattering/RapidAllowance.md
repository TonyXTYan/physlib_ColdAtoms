# Using the endpoint estimate on the moving strips

Module `PhyslibColdAtoms.Scattering.RapidAllowance`, source [`PhyslibColdAtoms/Scattering/RapidAllowance.lean`](../../../PhyslibColdAtoms/Scattering/RapidAllowance.lean).

## Overview

Divide the squared radial error by 50,000 and add the entire initial
preparation uncertainty in norm. Dividing by the square root of the
nominal volume gives two terms. For volume share u the flight term is
proportional to the inverse square root of t⁷u. The preparation term
is independent of t for a fixed u.

## Key results

* `StripDesign.rapid` gives a certified local allowance for any design.
* `StripDesign.rapid_lower` gives a necessary cost comparison for a
  single strip covering any fraction of the detuning interval.
* `StripDesign.rapid_at_full` simplifies the cost at full coverage.

## Hypotheses

Use the same hard sphere of unit radius, unit masses, ℏ = 1 and
common relative preparation within 10⁻⁹ in L² of the correlated shell.
The slab containing the selected momenta includes both translated
rungs and both shifts. Only the nominal error needs radial symmetry.

### `PhyslibColdAtoms.Scattering.StripDesign.radialFactor`

The coefficient after dividing the global estimate by 50,000
and by the full first-input volume 5 × 10⁻⁹.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.radialFactor (t : ℝ) : ℝ
```

Definition:

```lean
def radialFactor (t : ℝ) : ℝ :=
  if 1000 ≤ t then 33280000000000 else 5120000000000000
```

### `PhyslibColdAtoms.Scattering.StripDesign.flightRoot`

Root mean square allowance from finite flight, per unit label volume.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.flightRoot (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def flightRoot : ℝ := √(radialFactor D.time / (D.time ^ 7 * D.share))
```

### `PhyslibColdAtoms.Scattering.StripDesign.inputRoot`

Root mean square allowance from the preparation, per unit label volume.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.inputRoot (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def inputRoot : ℝ := √(2 / (10 ^ 10 * D.share))
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapid`

The inverse seventh power bound contributes only to the radial
part of the error on the slab.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.rapid (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.Allowance
```

Definition:

```lean
def rapid : D.Allowance where
  cost := (D.flightRoot + D.inputRoot) ^ 2
  nonneg := sq_nonneg _
  error := by
    intro g hg
    let r := D.flightRoot * √(volume.real D.selection.labels)
    have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hs : shellDistance D.time ^ 2 ≤ 50000 * r ^ 2 := by
      refine (radialFactor_bound D.time_pos).trans_eq ?_
      unfold r
      rw [mul_pow, D.flightRoot_sq,
        Real.sq_sqrt D.volume_pos.le, D.volume_share]
      have := D.share_pos
      have := D.time_pos
      field_simp
      ring
    refine (local_settling hr hs hg).trans_eq ?_
    rw [← D.preparation, show r = D.flightRoot * √(volume.real D.selection.labels) from rfl,
      ← add_mul, mul_pow, Real.sq_sqrt D.volume_pos.le]
```

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_at_full`

At full coverage neither term depends on a turn index.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_at_full (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : D.share = 1) (ht : 1000 ≤ D.time) :
  D.rapid.cost = (√(33280000000000 / D.time ^ 7) + √(2 / 10 ^ 10)) ^ 2
```

Hypotheses:

- `hu : D.share = 1`
- `ht : 1000 ≤ D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.rapid_lower`

A single strip at partial coverage pays at least the cube of the
share times the root error of a full strip of the same phase width.
The comparison allows the smaller coefficient even for early flights.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rapid_lower (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hr : D.radius = 0) :
  D.share ^ 3 * (√(33280000000000 / (320000 * D.width) ^ 7) + √(2 / 10 ^ 10)) ≤ √D.rapid.cost
```

Hypotheses:

- `hr : D.radius = 0`
