# Supporting planes for a faster approach to the outgoing shell

Module `PhyslibColdAtoms.Scattering.RapidPlanes`, source [`PhyslibColdAtoms/Scattering/RapidPlanes.lean`](../../../PhyslibColdAtoms/Scattering/RapidPlanes.lean).

## Overview

With a sharper flight estimate the trial count and the CHSH excess
favour different values of the two error amplitudes. Use a separate
affine function for each comparison. Nonnegative squares about the
two reference points verify the inequalities over the whole quadrant,
including the effect of rounding the coefficients.

## Key results

* `StripDesign.Tuned.ratePlane_sq` connects the trial comparison
  with the second moment polynomial.
* `StripDesign.Tuned.signalPlane_sq` connects the excess comparison
  with the relative weight seen by the filters.

## Hypotheses

The variables p and q are nonnegative. The trial comparison also
requires a nonnegative upper bound on the scan excess. Applying these
algebraic inequalities to the physical experiment requires the
corresponding weight and scan estimates.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.ratePlane`

Affine target for the trial count comparison.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.ratePlane (p q : ℝ) : ℝ
```

Definition:

```lean
def ratePlane (p q : ℝ) : ℝ :=
  0.95406995774190 + 2.57667515915392 * p + 5.34678042991206 * q
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.signalPlane`

Affine target for the all-pair CHSH excess comparison.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.signalPlane (p q : ℝ) : ℝ
```

Definition:

```lean
def signalPlane (p q : ℝ) : ℝ :=
  1.17110947981558 + 1.26011639908877 * p + 2.63975011586235 * q
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.ratePlane_sq`

The squared product of the scan bound and the affine trial target
is bounded by the scaled second moment polynomial.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.ratePlane_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
  (hr : 0 ≤ PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q) :
  (PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q *
        PhyslibColdAtoms.Scattering.StripDesign.Tuned.ratePlane p q) ^
      2 ≤
    2886310847029780e-17 *
      (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) -
          PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q / 8) *
        (1 + q ^ 2))
```

Hypotheses:

- `hp : 0 ≤ p`
- `hq : 0 ≤ q`
- `hr : 0 ≤ PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.signalPlane_sq`

For the excess comparison only one copy of the scan bound enters.
The right side includes the relative weight of one-sided admissions.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.signalPlane_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
  PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q *
      PhyslibColdAtoms.Scattering.StripDesign.Tuned.signalPlane p q ^ 2 ≤
    0.14282807782251384 * (1 + q ^ 2)
```

Hypotheses:

- `hp : 0 ≤ p`
- `hq : 0 ≤ q`
