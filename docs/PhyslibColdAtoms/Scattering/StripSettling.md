# A flight error bound per unit strip volume

Module `PhyslibColdAtoms.Scattering.StripSettling`, source [`PhyslibColdAtoms/Scattering/StripSettling.lean`](../../../PhyslibColdAtoms/Scattering/StripSettling.lean).

## Overview

The global squared settling error of the radial shell is at most
800/t³ for every positive time. Only one fifty-thousandth of this allowance is
needed in the slab covering both input branches. The preparation
error may concentrate there, so we include it in full.

For residual phase half-width h and volume share u, flight time is
at least 320000 h/u. Expressing the cost per unit first-input volume
in these two variables makes it applicable at short and long times.

## Key results

* `shellDistance_sq_cubic` bounds the global squared flight error for
  every positive time.
* `StripDesign.flightCost` separates flight and preparation costs.
* `StripDesign.slab_error` bounds the local squared discrepancy relative
  to first-input volume.
* `StripDesign.Allowance` pairs a cost with its uniform error proof.

## Hypotheses

The hard sphere has unit radius, the relative kinetic coefficient is
one and the input lies within 10⁻⁹ in L² of the specified radial shell.
Only the nominal shell is required to be rotationally invariant.

### `PhyslibColdAtoms.Scattering.shellDistance_sq_cubic`

Rounding the coefficient of the inverse cube upwards gives a
bound valid even before the large-time regime.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_sq_cubic {t : ℝ} (ht : 0 < t) :
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 ≤ 800 / t ^ 3
```

Hypotheses:

- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.StripDesign.flightCost`

Local squared error per unit nominal first-input volume. The first
term bounds the flight contribution, the second the preparation error.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.flightCost (h u : ℝ) : ℝ
```

Definition:

```lean
def flightCost (h u : ℝ) : ℝ :=
  (1 / 10 ^ 10) * u ^ 2 / h ^ 3 + (102 / 10 ^ 10) / u
```

### `PhyslibColdAtoms.Scattering.StripDesign.slab_error`

The whole slab, including the two branches of the moving filters,
uses at most the flight cost times the nominal first-input volume.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.slab_error (D : PhyslibColdAtoms.Scattering.StripDesign)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in PhyslibColdAtoms.Scattering.shearSlab,
      ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) k -
            PhyslibColdAtoms.Scattering.shellReference D.time k‖ ^
        2 ≤
    PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share *
      MeasureTheory.volume.real D.selection.labels
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.Allowance`

An error allowance per unit nominal volume, uniform in every permitted
preparation. Packaging the estimate with the cost ensures that optimisation
and the physical prediction always use the same hypothesis.

```lean
structure PhyslibColdAtoms.Scattering.StripDesign.Allowance (D : PhyslibColdAtoms.Scattering.StripDesign) :
  Type
```

Definition:

```lean
structure Allowance (D : StripDesign) where
  /-- Nonnegative upper bound on the squared discrepancy per unit volume. -/
  cost : ℝ
  /-- The root discrepancy is real and nonnegative. -/
  nonneg : 0 ≤ cost
  /-- Local estimate for the full perturbed wave on the two input bands. -/
  error : ∀ {g : SquareIntegrable}, ‖g - shellInput‖ ≤ 1 / 1000000000 →
    (∫ k in shearSlab, ‖sphereMeasurement D.time g k - shellReference D.time k‖ ^ 2) ≤
      cost * volume.real D.selection.labels
```

### `PhyslibColdAtoms.Scattering.StripDesign.cubic`

The inverse-cubic estimate gives the original local error allowance.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.cubic (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.Allowance
```

Definition:

```lean
def cubic : D.Allowance where
  cost := flightCost D.width D.share
  nonneg := by
    have := D.positive
    have := D.share_pos
    unfold flightCost
    positivity
  error := D.slab_error
```
