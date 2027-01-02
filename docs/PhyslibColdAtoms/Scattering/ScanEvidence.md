# Fixed-count evidence at the four preset scan phases

Module `PhyslibColdAtoms.Scattering.ScanEvidence`, source [`PhyslibColdAtoms/Scattering/ScanEvidence.lean`](../../../PhyslibColdAtoms/Scattering/ScanEvidence.lean).

## Overview

Use the same final product test on all pairs. The choice of four phases
is fixed by the model, with no fit to the measured records. The bound on
the fourth correlation uses both quadratures of the interference term.
Even with a moving source, 5 × 10¹⁴ pairs suffice at time 10⁹ on 901
strips. At rest the corresponding count is 2.9 × 10¹⁴.

## Key results

* `KickSelection.central_scan_test` and `KickSelection.strips_scan_test`
  use the mixed law, including one-sided events.
* `KickSelection.rest_central_test` and `KickSelection.rest_strips_test`
  use the original stationary detector laws.

## Hypotheses

Choose one test, count and flight time in advance. Each hypothesis
uses independent identically distributed records and independent fair
settings. The null has local responses with a setting-independent
hidden variable. The alternative has one pair per trial, the correlated
relative shell within the stated preparation error, a fixed drive and
phase error on each arm, and independent 85% detection. Each of the two
errors is at most 5%. These are sufficient counts and give no event rate.

### `PhyslibColdAtoms.Scattering.KickSelection.central_scan_test`

One moving-source strip at a preselected flight time.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_scan_test
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors
    (PhyslibColdAtoms.Scattering.KickSelection.centralMixedLaw ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) hs ht hu hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 945e-5 (59 * 10 ^ 16))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hl : L.IsLocal`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_scan_test`

At time 10⁹ the source may have a spread in all three directions
and the test uses 5 × 10¹⁴ incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_scan_test
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors
    (PhyslibColdAtoms.Scattering.KickSelection.stripsMixedLaw ν (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) hs hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 1085e-5 (5 * 10 ^ 14))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.rest_central_test`

At rest the central strip uses 3.1 × 10¹⁷ incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.rest_central_test
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) {t : ℝ} {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (ht : 100000000 ≤ t)
  (hu : t ≤ 1000000000) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors
    (PhyslibColdAtoms.Scattering.centralTrialLaw (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) ht hu hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 131e-4 (31 * 10 ^ 16))
```

Hypotheses:

- `hl : L.IsLocal`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.rest_strips_test`

At rest the 901 strips use 2.9 × 10¹⁴ incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.rest_strips_test
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  L.ControlsErrors
    (PhyslibColdAtoms.Scattering.phaseStripTrialLaw (p.scan 0) (p.scan (Real.pi / 2))
      (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject 143e-4 (29 * 10 ^ 13))
```

Hypotheses:

- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
