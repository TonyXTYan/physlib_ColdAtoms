# Limits on retuning the error inequalities

Module `PhyslibColdAtoms.Scattering.YoungBounds`, source [`PhyslibColdAtoms/Scattering/YoungBounds.lean`](../../../PhyslibColdAtoms/Scattering/YoungBounds.lean).

## Overview

Allow a separate positive parameter in each use of Young's inequality.
Completing the square eliminates all four parameters. Rounding the
resulting square roots outwards gives necessary conditions for any
choice in this family.

## Key results

* `StripDesign.Tuned` describes the coefficients available for a design.
* `StripDesign.Tuned.relax` gives bounds independent of the four parameters.

## Hypotheses

The algebra uses a certified local flight cost and the same shell, overlap and
pulse estimates as the short experiment. The bounds constrain this
family of estimates. They do not give an obstruction for other methods.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned`

Coefficients obtained by independently tuning four positive parameters
for one strip design and a certified local allowance. The default uses
the inverse-cubic estimate. The volume used for T is the nominal first-input volume.

```lean
structure PhyslibColdAtoms.Scattering.StripDesign.Tuned (D : PhyslibColdAtoms.Scattering.StripDesign)
  (J : D.Allowance := D.cubic) : Type
```

Definition:

```lean
structure Tuned (D : StripDesign) (J : D.Allowance := D.cubic) where
  /-- Joint weight floor per unit volume. -/
  T : ℝ
  /-- Squared amplitude mismatch allowance relative to joint weight. -/
  δ : ℝ
  /-- One-sided allowance relative to joint weight. -/
  ρ : ℝ
  /-- CHSH excess floor per pair seen by either filter. -/
  z : ℝ
  /-- Second moment allowance per seen pair for the product test. -/
  v : ℝ
  /-- Joint weight is bounded away from zero. -/
  T_pos : 0 < T
  /-- The squared mismatch allowance is nonnegative. -/
  defect : 0 ≤ δ
  /-- The one-sided allowance is nonnegative. -/
  single : 0 ≤ ρ
  /-- The excess floor is nonnegative. -/
  margin : 0 ≤ z
  /-- Either estimate for the fourth correlation may be used. -/
  moment : min 0.425 (0.379 + 4.25 * δ) ≤ v + z / 8
  /-- The lower weight estimate permits a positive trade parameter. -/
  weight : ∃ a : ℝ, 0 < a ∧
    T ≤ 2 * (a / (a + 1)) * 0.959 * 0.997 - a * J.cost
  /-- The mismatch estimate balances flight and reference discrepancies. -/
  mismatch : ∃ b : ℝ, 0 < b ∧
    2 * (1 + b) * J.cost +
      (1 + 1 / b) * (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2) ≤ δ * T
  /-- The one-sided estimate balances boundary volume and flight error. -/
  solo : ∃ c : ℝ, 0 < c ∧
    0.012 * (1 + 1 / c) + 2 * (c + 1) * J.cost ≤ ρ * T
  /-- The scan allows a positive parameter for the interference term. -/
  scan : ∃ τ : ℝ, 0 < τ ∧
    z + (1.734 + z) * ρ ≤ 0.08632 - 0.09195 * τ - (2.04355 + 0.09195 / (2 * τ)) * δ
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.mismatch_lower`

A lower bound on the required root discrepancy allowance from
any lower estimate on the root mean square reference error.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.mismatch_lower
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J) {r : ℝ}
  (hr : r ^ 2 ≤ D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2) :
  r + 1.414213562373095 * √J.cost ≤ √E.δ * √E.T
```

Hypotheses:

- `hr : r ^ 2 ≤ D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.relax`

Eliminating the four tuning parameters gives necessary bounds on joint
weight, mismatch, one-sided weight and CHSH excess. The numerical constants
are rounded in directions that preserve every feasible choice.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.relax {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) :
  have y := √J.cost;
  have w := √E.T;
  w + y ≤ 1.382839831650796 ∧
    0.577347017245277 * D.width + 8676986970408e-17 + 1.414213562373095 * y ≤ √E.δ * w ∧
      0.109544511501033 + 1.414213562373095 * y ≤ √E.ρ * w ∧
        E.z + (1.734 + E.z) * E.ρ + 2.04355 * E.δ + 0.130036937060206 * √E.δ ≤ 8632e-5
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.fraction`

Joint admission floor obtained before rounding the weight ratio.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.fraction {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) : ℝ
```

Definition:

```lean
def fraction : ℝ := (5 / 10 ^ 9) * D.share * E.T / 0.0681
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.bet`

Product multiplier at the chosen margin and second moment allowance.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.bet {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) : ℝ
```

Definition:

```lean
def bet : ℝ := E.z / (16 * E.v)
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.z_le`

The fully coherent scan sets an upper limit on the margin.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.z_le {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) : E.z ≤ 8632e-5
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.moment_le`

Both ways of estimating the fourth correlation give a positive
second moment allowance.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.moment_le
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J) : 0.3682 ≤ E.v
```
