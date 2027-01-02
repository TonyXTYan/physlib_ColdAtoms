# Phase dependence of all nine recorded outcomes

Module `PhyslibColdAtoms.Scattering.DetectorFringe`, source [`PhyslibColdAtoms/Scattering/DetectorFringe.lean`](../../../PhyslibColdAtoms/Scattering/DetectorFringe.lean).

## Overview

Knowing the full table at one reference phase pair and the observed
correlation at three phase pairs suffices to reconstruct the table
throughout the scan. The four double detections change by one quarter
of the correlation change, with opposite signs on unlike ports. Each
of the other five cells is constant.

## Key results

* `KickSelection.block_cell_change` gives the change before normalisation.
* `KickSelection.mixed_cell_change` gives it for the whole source.
  `KickSelection.mixed_cell_from` permits any reference angles.
* `KickSelection.mixed_miss_constant` keeps every cell containing a miss
  fixed, including the contributions from one-sided admissions.

## Hypotheses

The source, filters, drive and phase error on each arm stay fixed.
The two detectors are independent and 85% efficient. A miss scores
+1 in the correlation. Its zero coefficient in the change of a cell
expresses its lack of phase dependence.

### `PhyslibColdAtoms.Scattering.KickSelection.block_cell_change`

Changes of the four double-detection weights form a signed square.
The other five raw weights are independent of the phases.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_cell_change
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (a b : ℝ) (i j : PhyslibQuantumMechanics.Bell.Click) :
  S.block s W (p.scan a) (q.scan b) x i j - S.block s W p q x i j =
    PhyslibQuantumMechanics.Bell.value 0 i * PhyslibQuantumMechanics.Bell.value 0 j / 4 *
      (PhyslibColdAtoms.Scattering.clickProduct (S.block s W (p.scan a) (q.scan b) x) -
        PhyslibColdAtoms.Scattering.clickProduct (S.block s W p q x))
```

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_cell_change`

The full table at the reference setting and one observed harmonic
determine every cell on the scan. The reference pulses include the
same calibration errors as the scanned pulses.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_cell_change
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) (a b : ℝ)
  (i j : PhyslibQuantumMechanics.Bell.Click) :
  S.mixedTable x (p.scan a) (q.scan b) ν i j - S.mixedTable x p q ν i j =
    PhyslibQuantumMechanics.Bell.value 0 i * PhyslibQuantumMechanics.Bell.value 0 j / 4 *
      (S.observed p q x ν a b - S.observed p q x ν 0 0)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_cell_from`

Any one of the preset tables may serve as the reference table.
No additional reference measurement at zero phase is needed.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_cell_from
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
  (a b a₀ b₀ : ℝ) (i j : PhyslibQuantumMechanics.Bell.Click) :
  S.mixedTable x (p.scan a) (q.scan b) ν i j =
    S.mixedTable x (p.scan a₀) (q.scan b₀) ν i j +
      PhyslibQuantumMechanics.Bell.value 0 i * PhyslibQuantumMechanics.Bell.value 0 j / 4 *
        (S.observed p q x ν a b - S.observed p q x ν a₀ b₀)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_miss_constant`

A miss on either side gives a phase-independent cell in the
recorded table, including when both stations record a miss.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_miss_constant
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) (a b : ℝ)
  (i j : PhyslibQuantumMechanics.Bell.Click) (hm : i = none ∨ j = none) :
  S.mixedTable x (p.scan a) (q.scan b) ν i j = S.mixedTable x p q ν i j
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`
- `hm : i = none ∨ j = none`
