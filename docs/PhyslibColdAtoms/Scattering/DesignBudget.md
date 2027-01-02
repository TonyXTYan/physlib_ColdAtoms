# Weight and mismatch for a variable strip design

Module `PhyslibColdAtoms.Scattering.DesignBudget`, source [`PhyslibColdAtoms/Scattering/DesignBudget.lean`](../../../PhyslibColdAtoms/Scattering/DesignBudget.lean).

## Overview

On both inputs the sheared coordinate and the two transverse coordinates
keep the shell weight at least 0.959. Accounting for opposite local shifts
and the finite flight leaves at least 1.91 times the nominal label volume
as joint weight. The norm of the full state then gives a joint fraction
of at least 28 times that volume. On the boundary we use the upper bound
one on the reference amplitude. At most 0.64% as much weight is admitted
on just one arm as on both.

## Key results

* `StripDesign.shell_lower` bounds both reference branch weights.
* `StripDesign.mismatch` includes the integrated phase error and the
  absolute preparation and flight errors.
* `StripDesign.budget` supplies all three bounds for a single allowed
  half total momentum.

## Hypotheses

Flight time is at least 10⁸ and first-input volume at least 10⁻¹¹. The masses, hard-sphere
radius and kinetic coefficient are one. Each half total momentum lies
in the allowed box and the relative input is within 10⁻⁹ in L² of the
specified shell. The bounds precede any setting choice or detector loss.

### `PhyslibColdAtoms.Scattering.StripDesign.mismatch`

Integrated squared amplitude discrepancy relative to joint weight.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.mismatch (h : ℝ) : ℝ
```

Definition:

```lean
def mismatch (h : ℝ) : ℝ := 0.177 * h ^ 2 + 0.000053 * h + 0.000022
```

### `PhyslibColdAtoms.Scattering.StripDesign.shell_lower`

The entire selection is close to the radial maximum on both branches,
including the outer edges of the extreme turns.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shell_lower (D : PhyslibColdAtoms.Scattering.StripDesign)
  {k : PhyslibColdAtoms.Scattering.Space3} (hk : k ∈ D.selection.labels) :
  0.959 ≤ ‖PhyslibColdAtoms.Scattering.shellBeam k‖ ^ 2 ∧
    0.959 ≤ ‖PhyslibColdAtoms.Scattering.shellBeam (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^ 2
```

Hypotheses:

- `hk : k ∈ D.selection.labels`

### `PhyslibColdAtoms.Scattering.StripDesign.full_weight`

The norm stays positive with the allowed preparation error, and
the packet has squared mass at most 0.0681.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.full_weight (D : PhyslibColdAtoms.Scattering.StripDesign)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  0 < ‖PhyslibColdAtoms.Scattering.sphereMeasurement D.time g‖ ^ 2 ∧
    ‖PhyslibColdAtoms.Scattering.sphereMeasurement D.time g‖ ^ 2 ≤ 681e-4
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.budget`

For each allowed sector the normalised joint weight reaches the
admission floor. The squared discrepancy and both one-sided weights
together are controlled relative to the joint weight.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.budget (D : PhyslibColdAtoms.Scattering.StripDesign)
  {s : PhyslibColdAtoms.Scattering.Space3} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (he : D.Eligible) (hs : D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  D.selection.Budget s (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) D.admission
    (PhyslibColdAtoms.Scattering.StripDesign.mismatch D.width) 64e-4
```

Hypotheses:

- `he : D.Eligible`
- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
