# Four preset phases on a source with momentum spread

Module `PhyslibColdAtoms.Scattering.ScanBell`, source [`PhyslibColdAtoms/Scattering/ScanBell.lean`](../../../PhyslibColdAtoms/Scattering/ScanBell.lean).

## Overview

The exact phase dependence strengthens the all-pair guarantee at the
original four settings. There is no search over measured scores. At
time 10⁹ the 901-strip selection gives an excess above 1.78 × 10⁻¹¹
throughout the allowed momentum box, and above 2.34 × 10⁻¹¹ at rest.
The corresponding single-strip bounds hold throughout [10⁸,10⁹].

## Key results

* `KickSelection.mixed_scan_margin` works with any uniform bounds on
  joint admission, mismatch and one-sided admission.
* `KickSelection.central_scan_excess` and `KickSelection.strips_scan_excess`
  use the fraction of all pairs accepted on at least one side.
* `KickSelection.central_scan_bell` and `KickSelection.strips_scan_bell`
  compare the moving and stationary guarantees.
* `KickSelection.box_scan_bell` exhibits a source with positive variance
  in every direction and one fixed set of pulses.

## Hypotheses

One distinguishable pair, unit masses, unit sphere, ℏ = 1, a common
relative input within 10⁻⁹ in absolute L² norm of the correlated shell
and a setting-independent mixture in the box of `SmallBoost`. Fixed
filters, calibrated square pulses with the drive and phase error fixed
on each arm and independent 85% detection. No further interaction or
spontaneous emission during the pulses. No postselection.

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_scan_margin`

Pass one common scan bound through the source average.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_scan_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {f «δ» ρ z τ : ℝ}
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s)
  (H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Budget s x f «δ» ρ) (hτ : 0 < τ)
  (hz : 0 ≤ z)
  (hm : z + (1.734 + z) * ρ ≤ 8632e-5 - 9195e-5 * τ - (2.04355 + 9195e-5 / (2 * τ)) * «δ») :
  f ≤ S.fraction x ν ∧
    2 + z * S.fraction x ν ≤
      S.mixedCHSH x ν (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
        (q.scan (5 * Real.pi / 4))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Budget s x f «δ» ρ`
- `hτ : 0 < τ`
- `hz : 0 ≤ z`
- `hm : z + (1.734 + z) * ρ ≤ 8632e-5 - 9195e-5 * τ - (2.04355 + 9195e-5 / (2 * τ)) * «δ»`

### `PhyslibColdAtoms.Scattering.KickSelection.singleWeight_zero`

At zero total momentum the one-sided weight vanishes exactly.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.singleWeight_zero
  (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : S.singleWeight 0 x = 0
```

### `PhyslibColdAtoms.Scattering.KickSelection.seen_zero`

The fraction seen at rest is the original stationary admission fraction.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.seen_zero (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  S.seen 0 x = PhyslibColdAtoms.Scattering.pairedWeight S.labels x
```

### `PhyslibColdAtoms.Scattering.KickSelection.rest_scan_margin`

At rest one may set the one-sided penalty to zero, even when the
available bound on the joint region was uniform across the whole box.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.rest_scan_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {f «δ» ρ z τ : ℝ} (ho : S.Overlap 0)
  (H : S.Budget 0 x f «δ» ρ) (hτ : 0 < τ) (hz : 0 ≤ z)
  (hm : z ≤ 8632e-5 - 9195e-5 * τ - (2.04355 + 9195e-5 / (2 * τ)) * «δ») :
  f ≤ PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2 ∧
    2 + z * (PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2) ≤
      S.chsh (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
        x
```

Hypotheses:

- `ho : S.Overlap 0`
- `H : S.Budget 0 x f «δ» ρ`
- `hτ : 0 < τ`
- `hz : 0 ≤ z`
- `hm : z ≤ 8632e-5 - 9195e-5 * τ - (2.04355 + 9195e-5 / (2 * τ)) * «δ»`

### `PhyslibColdAtoms.Scattering.KickSelection.central_scan_excess`

Central strip with a single pair of reference settings for all momenta.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_scan_excess
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {t : ℝ} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  303 / 10 ^ 15 ≤ PhyslibColdAtoms.Scattering.KickSelection.central.fraction y ν ∧
    2 + 572e-4 * PhyslibColdAtoms.Scattering.KickSelection.central.fraction y ν ≤
      PhyslibColdAtoms.Scattering.KickSelection.central.mixedCHSH y ν (p.scan 0)
        (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_scan_excess`

The tighter mismatch budget on 901 strips allows a larger excess per seen pair.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_scan_excess
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  276 / 10 ^ 12 ≤ PhyslibColdAtoms.Scattering.KickSelection.strips.fraction y ν ∧
    2 + 646e-4 * PhyslibColdAtoms.Scattering.KickSelection.strips.fraction y ν ≤
      PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH y ν (p.scan 0)
        (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`

### `PhyslibColdAtoms.Scattering.KickSelection.rest_central_excess`

One strip at rest, with the admission bound used in the moving test.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.rest_central_excess
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) {t : ℝ}
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  have f :=
    PhyslibColdAtoms.Scattering.pairedWeight
        PhyslibColdAtoms.Scattering.KickSelection.central.labels y /
      ‖y‖ ^ 2;
  303 / 10 ^ 15 ≤ f ∧
    2 + 791e-4 * f ≤
      PhyslibColdAtoms.Scattering.KickSelection.central.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y
```

Hypotheses:

- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.rest_strips_excess`

The stationary 901-strip score retains the entire jointly admitted excess.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.rest_strips_excess
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  have f :=
    PhyslibColdAtoms.Scattering.pairedWeight PhyslibColdAtoms.Scattering.KickSelection.strips.labels
        y /
      ‖y‖ ^ 2;
  276 / 10 ^ 12 ≤ f ∧
    2 + 848e-4 * f ≤
      PhyslibColdAtoms.Scattering.KickSelection.strips.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y
```

Hypotheses:

- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.central_scan_bell`

Central strip at a fixed time in the flight interval, allowing motion
in the first inequality and assuming a stationary source in the second.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_scan_bell
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {t : ℝ} {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (ht : 100000000 ≤ t) (hu : t ≤ 1000000000)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  2 + 173 / 10 ^ 16 <
      PhyslibColdAtoms.Scattering.KickSelection.central.mixedCHSH y ν (p.scan 0)
        (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) ∧
    2 + 239 / 10 ^ 16 <
      PhyslibColdAtoms.Scattering.KickSelection.central.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_scan_bell`

The 901-strip test at time 10⁹, with and without total-momentum spread.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_scan_bell
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  2 + 178 / 10 ^ 13 <
      PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH y ν (p.scan 0)
        (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) ∧
    2 + 234 / 10 ^ 13 <
      PhyslibColdAtoms.Scattering.KickSelection.strips.chsh (p.scan 0) (p.scan (Real.pi / 2))
        (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4)) y
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.box_scan_bell`

Concrete moving source, nominal drives and the original phase choices.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.box_scan_bell :
  2 + 178 / 10 ^ 13 <
    PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH
      (PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000
        PhyslibColdAtoms.Scattering.shellInput)
      PhyslibColdAtoms.Scattering.boxSource (PhyslibColdAtoms.Scattering.KickSetting.nominal 0)
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (Real.pi / 2))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (3 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (5 * Real.pi / 4))
```
