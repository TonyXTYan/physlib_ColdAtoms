# Averaging the phase error across each strip

Module `PhyslibColdAtoms.Scattering.StripResidual`, source [`PhyslibColdAtoms/Scattering/StripResidual.lean`](../../../PhyslibColdAtoms/Scattering/StripResidual.lean).

## Overview

A half-width h bounds every residual phase by h, but only the edges
attain that value. Reducing the half-width to r keeps the fraction r/h
of the original volume. On this smaller set the two reference amplitudes
differ by at most r + 0.0001. Integrating the resulting tail bound gives
the mean square of r + 0.0001 over 0 ≤ r ≤ h, with leading term h²/3.
The actual scattering state pays one global error for the two inputs.

## Key results

* `StripDesign.reference_le` bounds the amplitude difference throughout
  the selected strips.
* `StripDesign.reference_sq_le` integrates the squared difference.
* `StripDesign.defect_le` transfers this bound to the finite flight.

## Hypotheses

The strip centres are full turns of the relative free phase. The whole
selection fits the certified detuning range. The sphere has unit radius
and the relative kinetic coefficient is one. The finite flight starts
within 10⁻⁹ in L² of the reference input. No uniform pointwise control
of the actual scattering state is assumed.

### `PhyslibColdAtoms.Scattering.StripDesign.reference_le`

The reference mismatch costs at most the phase half-width plus
0.0001 for the radial change in amplitude and scattering phase.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.reference_le (D : PhyslibColdAtoms.Scattering.StripDesign)
  {k : PhyslibColdAtoms.Scattering.Space3} (hk : k ∈ D.selection.labels) :
  ‖PhyslibColdAtoms.Scattering.shellReference D.time k -
        PhyslibColdAtoms.Scattering.shellReference D.time (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤
    D.width + 1e-4
```

Hypotheses:

- `hk : k ∈ D.selection.labels`

### `PhyslibColdAtoms.Scattering.StripDesign.reference_sq_le`

Mean square of the reference mismatch. The residual phase contributes
h²/3 and the other two terms account for the amplitude and phase correction.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.reference_sq_le
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in D.selection.labels,
      ‖PhyslibColdAtoms.Scattering.shellReference D.time k -
            PhyslibColdAtoms.Scattering.shellReference D.time
              (k + PhyslibColdAtoms.Scattering.kickQ)‖ ^
        2 ≤
    (D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2) * MeasureTheory.volume.real D.selection.labels
```

### `PhyslibColdAtoms.Scattering.StripDesign.defect_le`

An L² perturbation affects the entire selection only once.
Here the coefficient 1.01 on the integrated reference error is paired
with a coefficient of 202 on the complete squared preparation and
finite-flight discrepancy from time 10⁸ onwards.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.defect_le (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  ∫ (k : PhyslibColdAtoms.Scattering.Space3) in D.selection.labels,
      PhyslibColdAtoms.Scattering.kickDefect
        (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) k ≤
    202 * (2 / 10 ^ 18) +
      1.01 * (D.width ^ 2 / 3 + 1e-4 * D.width + 1e-4 ^ 2) *
        MeasureTheory.volume.real D.selection.labels
```

Hypotheses:

- `ht : 100000000 ≤ D.time`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
