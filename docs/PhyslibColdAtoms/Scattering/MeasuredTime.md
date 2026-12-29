# Time continuity of the recorded cells

Module `PhyslibColdAtoms.Scattering.MeasuredTime`, source [`PhyslibColdAtoms/Scattering/MeasuredTime.lean`](../../../PhyslibColdAtoms/Scattering/MeasuredTime.lean).

## Overview

The collision flow is continuous in L² outside the core and vanishes inside it.
Plancherel transfers this continuity to measured momenta. A detector cell uses
two momentum amplitudes a fixed kick apart. Along a sufficiently fast subsequence
their squared norms have an integrable majorant. This lets us pass to the limit
without assuming pointwise continuity of any L² representative.

## Key results

* `LongTail.continuous_measuredFlight` gives continuity in L² for the measured wave.
* `KickSelection.continuous_mixedTable` gives continuity of each source-averaged cell.
* `StripDesign.continuous_strip_table` specialises to fixed physical strips.

## Hypotheses

The pulse settings, input and source distribution stay fixed as flight time varies.
The allowed source shifts give a normalised table almost surely, including missed
detections. No density or regularity of the distribution of flight times is needed.

### `PhyslibColdAtoms.Scattering.LongTail.continuous_measuredFlight`

The momentum amplitudes depend continuously on the duration of the flight in L².

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_measuredFlight
  {L : PhyslibColdAtoms.Scattering.LongTail} {R D c : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  Continuous fun t => PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.KickSelection.continuous_mixedTable`

Fixed detector settings and a fixed source give continuous cell probabilities
along every continuous path of nonzero relative states.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.continuous_mixedTable {α β : ℝ}
  (S : PhyslibColdAtoms.Scattering.KickSelection) (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β)
  {x : ℝ → PhyslibColdAtoms.Scattering.SquareIntegrable} (hx : Continuous x)
  (hn : ∀ (t : ℝ), 0 < ‖x t‖ ^ 2) (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s)
  (i j : PhyslibQuantumMechanics.Bell.Click) : Continuous fun t => S.mixedTable (x t) a b ν i j
```

Hypotheses:

- `hx : Continuous x`
- `hn : ∀ (t : ℝ), 0 < ‖x t‖ ^ 2`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`

### `PhyslibColdAtoms.Scattering.StripDesign.continuous_strip_table`

Every recorded cell, including the double miss, is continuous in flight time
for a fixed physical strip design and a fixed admissible source.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.continuous_strip_table
  (D : PhyslibColdAtoms.Scattering.StripDesign) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) {α β : ℝ}
  (p : PhyslibColdAtoms.Scattering.KickSetting α) (q : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (i j : PhyslibQuantumMechanics.Bell.Click) :
  Continuous fun t =>
    D.selection.mixedTable (PhyslibColdAtoms.Scattering.sphereMeasurement t g) p q ν i j
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
