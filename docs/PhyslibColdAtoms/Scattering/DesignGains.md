# Quantities to optimise in a moving-source Bell test

Module `PhyslibColdAtoms.Scattering.DesignGains`, source [`PhyslibColdAtoms/Scattering/DesignGains.lean`](../../../PhyslibColdAtoms/Scattering/DesignGains.lean).

## Overview

The same two positive functions of residual phase half-width enter
every design. The excess per seen pair is bounded below by a quadratic
and the second moment per seen pair is bounded above by another. The
incident fraction supplies the dependence on flight time and count.

The fixed-count product test needs n times the information bound to be
at least 1536. This is a sufficient condition for a particular test.
Maximising the certified excess instead gives a different design.

## Key results

* `StripDesign.admission` measures the guaranteed fraction on both arms.
* `StripDesign.excess` is the guaranteed CHSH excess per incident pair.
* `StripDesign.rate` determines the sufficient sample size.
* `StripDesign.tolerance` bounds the shear of total momentum.

## Hypotheses

These definitions are algebraic. Their statistical interpretation uses
the moving-source model and requires nominal first-input volume at
least 10⁻¹¹ and flight time at least 10⁸. The optimisation compares these
bounds, with no assumption on the time required to prepare a pair.

### `PhyslibColdAtoms.Scattering.StripDesign.margin`

Lower bound on the CHSH excess per pair seen by either filter.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.margin (h : ℝ) : ℝ
```

Definition:

```lean
def margin (h : ℝ) : ℝ := 0.074 - 0.055 * h - 0.36 * h ^ 2
```

### `PhyslibColdAtoms.Scattering.StripDesign.moment`

Upper bound on the second moment of the change in wins per seen pair.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.moment (h : ℝ) : ℝ
```

Definition:

```lean
def moment (h : ℝ) : ℝ := 0.37 + 0.007 * h + 0.8 * h ^ 2
```

### `PhyslibColdAtoms.Scattering.StripDesign.margin_pos`

Even the widest strips in the comparison have a positive margin.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.margin_pos {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 0.3) :
  0 < PhyslibColdAtoms.Scattering.StripDesign.margin h
```

Hypotheses:

- `hl : 0 ≤ h`
- `hu : h ≤ 0.3`

### `PhyslibColdAtoms.Scattering.StripDesign.moment_pos`

The second moment allowance is strictly positive.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.moment_pos {h : ℝ} (hh : 0 ≤ h) :
  0 < PhyslibColdAtoms.Scattering.StripDesign.moment h
```

Hypotheses:

- `hh : 0 ≤ h`

### `PhyslibColdAtoms.Scattering.StripDesign.density`

The number of turns per unit flight time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.density (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def density : ℝ := (2 * (D.radius : ℝ) + 1) / D.time
```

### `PhyslibColdAtoms.Scattering.StripDesign.tolerance`

Maximum allowed absolute difference between the first two
components of the **total** momentum of the incident pair.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.tolerance (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def tolerance : ℝ := 0.004 * D.width / D.time
```

### `PhyslibColdAtoms.Scattering.StripDesign.Eligible`

The long-flight estimate applies and the first-input volume is large
enough to absorb the absolute preparation and finite-flight errors.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Eligible (D : PhyslibColdAtoms.Scattering.StripDesign) :
  Prop
```

Definition:

```lean
def Eligible : Prop := 100000000 ≤ D.time ∧ 1 / 10 ^ 11 ≤ volume.real D.selection.labels
```

### `PhyslibColdAtoms.Scattering.StripDesign.admission`

Guaranteed joint admission probability, including both input rungs.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.admission (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def admission : ℝ := 0.0448 * D.width * D.density
```

### `PhyslibColdAtoms.Scattering.StripDesign.excess`

Lower bound on S − 2 with the four phases fixed in advance.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.excess (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def excess : ℝ := D.admission * margin D.width
```

### `PhyslibColdAtoms.Scattering.StripDesign.rate`

The product test succeeds at n times this bound at least 1536.
This quantity is dimensionless and does not count events per second.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.rate (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def rate : ℝ := D.admission * (margin D.width ^ 2 / moment D.width)
```

### `PhyslibColdAtoms.Scattering.StripDesign.bet`

Bet fixed before any records are collected.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.bet (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def bet : ℝ := margin D.width / (16 * moment D.width)
```

### `PhyslibColdAtoms.Scattering.StripDesign.eligible_iff`

This form of the volume condition is convenient for numerical designs.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.eligible_iff (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.Eligible ↔ 100000000 ≤ D.time ∧ D.time ≤ 160000000 * D.width * (2 * ↑D.radius + 1)
```

### `PhyslibColdAtoms.Scattering.StripDesign.admission_eq`

The admission floor is 28 times the nominal label volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.admission_eq (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.admission = 28 * MeasureTheory.volume.real D.selection.labels
```

### `PhyslibColdAtoms.Scattering.StripDesign.admission_pos`

The rational coefficient accounts for two branches, pulse-independent
filter losses and the normalisation of the incident state.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.admission_pos
  (D : PhyslibColdAtoms.Scattering.StripDesign) : 0 < D.admission
```

### `PhyslibColdAtoms.Scattering.StripDesign.rate_pos`

The two positive factors give a strictly positive trial bound.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.rate_pos (D : PhyslibColdAtoms.Scattering.StripDesign) :
  0 < D.rate
```

### `PhyslibColdAtoms.Scattering.StripDesign.bet_mem`

The bet is in the allowed open interval for the product test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.bet_mem (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.bet ∈ Set.Ioo 0 1
```

### `PhyslibColdAtoms.Scattering.StripDesign.bet_eq`

The trial bound uses the largest bet allowed by these two
quadratic estimates.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.bet_eq (D : PhyslibColdAtoms.Scattering.StripDesign) :
  16 * D.bet * PhyslibColdAtoms.Scattering.StripDesign.moment D.width =
    PhyslibColdAtoms.Scattering.StripDesign.margin D.width
```

### `PhyslibColdAtoms.Scattering.StripDesign.count_iff`

The stated sufficient count is the product test's exponent condition
after substituting the bet and the joint fraction floor.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.count_iff (D : PhyslibColdAtoms.Scattering.StripDesign)
  (n : ℕ) :
  1536 ≤ ↑n * D.rate ↔
    6 ≤ ↑n * D.bet ^ 2 * (PhyslibColdAtoms.Scattering.StripDesign.moment D.width * D.admission)
```
