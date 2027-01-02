# Separate calibrations at the four phases

Module `PhyslibColdAtoms.Scattering.SeparateCalibration`, source [`PhyslibColdAtoms/Scattering/SeparateCalibration.lean`](../../../PhyslibColdAtoms/Scattering/SeparateCalibration.lean).

## Overview

The smaller one-sided cost needs only the calibration of the pulse
on the arm that passes. Retain the earlier bound on the joint term
and the earlier fourth-setting disagreement estimate. This isolates
the gain that remains without a common calibration across phases.

## Key results

* `KickSelection.mixed_calibrated_margin` uses separate pulse bounds.
* `KickSelection.central_calibrated_test` and
  `KickSelection.strips_calibrated_test` give both the all-pair
  excess and fixed-count tests with momentum spread.

## Hypotheses

Each of the four settings has its own fixed drive and phase error
inside the calibration tolerance. Each trial uses the same source law
in the allowed momentum box, common relative input, unit hard sphere,
coherent filters and independent 85% detection. For the tests, choose
a single setting family, flight time and count in advance. The records
are independent and identically distributed with uniform independent
settings under both the local null and the stated alternative.

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_calibrated_margin`

A calibrated one-sided penalty and a joint estimate allowing
independent calibration errors on the four settings.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_calibrated_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {f «δ» ρ z : ℝ}
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s)
  (H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Budget s x f «δ» ρ) (hz : 0 ≤ z)
  (hm : z + (1.734 + z) * ρ ≤ 698e-4 - 2.555 * «δ») :
  f ≤ S.fraction x ν ∧ 2 + z * S.fraction x ν ≤ S.mixedCHSH x ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Budget s x f «δ» ρ`
- `hz : 0 ≤ z`
- `hm : z + (1.734 + z) * ρ ≤ 698e-4 - 2.555 * «δ»`

### `PhyslibColdAtoms.Scattering.KickSelection.central_calibrated_test`

A central-strip excess above 1.35 × 10⁻¹⁴ with each testing error
at most 5% for 1.07 × 10¹⁸ incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_calibrated_test
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  2 + 135 / 10 ^ 16 <
      PhyslibColdAtoms.Scattering.KickSelection.central.mixedCHSH
        (PhyslibColdAtoms.Scattering.sphereMeasurement t g) ν a b c d ∧
    L.ControlsErrors
      (PhyslibColdAtoms.Scattering.KickSelection.centralMixedLaw ν a b c d hs ht hu hg)
      (PhyslibColdAtoms.Scattering.BellLaw.productReject 667e-5 (107 * 10 ^ 16))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hl : L.IsLocal`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_calibrated_test`

With all 901 strips at time 10⁹, an excess above 1.36 × 10⁻¹¹.
The two testing errors are each at most 5% for 9.6 × 10¹⁴ incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_calibrated_test
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  2 + 136 / 10 ^ 13 <
      PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH
        (PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g) ν a b c d ∧
    L.ControlsErrors (PhyslibColdAtoms.Scattering.KickSelection.stripsMixedLaw ν a b c d hs hg)
      (PhyslibColdAtoms.Scattering.BellLaw.productReject 738e-5 (96 * 10 ^ 13))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hl : L.IsLocal`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
