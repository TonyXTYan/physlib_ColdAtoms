# Joint admission, Bell excess and power without a lower time cut

Module `PhyslibColdAtoms.Scattering.ShortBell`, source [`PhyslibColdAtoms/Scattering/ShortBell.lean`](../../../PhyslibColdAtoms/Scattering/ShortBell.lean).

## Overview

Use the local flight error in the same four detector tables as for
long flights. A fixed comparison parameter 0.01 gives a margin whose
two main costs are quadratic in phase width and linear in flight error.
Round the coefficients outward so that their balance at full coverage
has a rational optimum. A second moment allowance of 0.371 per seen
pair reduces the fixed-count test to a single rate comparison.

## Key results

* `StripDesign.short_joint` bounds admission by both filters.
* `StripDesign.short_bell` bounds the CHSH score of the entire ensemble.
* `StripDesign.short_scores` gives the two score estimates together.
* `StripDesign.short_test` controls both errors under the short-flight rule.
* `StripDesign.short_test_of_bounds` also allows one fixed bet to
  serve a whole interval of possible flight times.

## Hypotheses

One distinguishable pair per trial, unit masses and sphere, ℏ = 1,
a common relative shell with arbitrary L² perturbation at most 10⁻⁹
and a setting-independent law of half total momentum in the allowed
box. Coherent local filters, one fixed calibration per arm, square
pulses on the full ladders, no further interactions or emission and
independent 85% detection. The flight error, margin and second moment
must meet the stated inequalities. For the test select one count in
advance. Under either hypothesis use independent identically distributed
records with independent uniform settings. The null has local responses
and a setting-independent hidden variable.

### `PhyslibColdAtoms.Scattering.StripDesign.short_scan_bound`

The quadratic and inverse-cubic penalties fit the calibrated
margin with comparison parameter 0.01.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_scan_bound
  (D : PhyslibColdAtoms.Scattering.StripDesign) :
  D.shortMargin + (1.734 + D.shortMargin) * D.shortSingle ≤
    8632e-5 - 9195e-5 * 1e-2 - (2.04355 + 9195e-5 / (2 * 1e-2)) * D.shortDefect
```

### `PhyslibColdAtoms.Scattering.StripDesign.shortBet`

The short-flight product multiplier uses the 0.371 moment allowance.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.shortBet (D : PhyslibColdAtoms.Scattering.StripDesign) : ℝ
```

Definition:

```lean
def shortBet : ℝ := D.shortMargin / (16 * 0.371)
```

### `PhyslibColdAtoms.Scattering.StripDesign.Ready`

Conditions for the fixed short-flight rate to imply the statistical
guarantee. The moment bound uses both quadratures at the fourth setting.

```lean
structure PhyslibColdAtoms.Scattering.StripDesign.Ready (D : PhyslibColdAtoms.Scattering.StripDesign) : Prop
```

Definition:

```lean
structure Ready : Prop where
  /-- Absolute discrepancy relative to nominal label volume. -/
  cost : flightCost D.width D.share ≤ 0.000008
  /-- The assigned multiplier is strictly positive. -/
  positive : 0 < D.shortMargin
  /-- Disagreement is small enough for a 0.371 second moment allowance. -/
  fourth : 1.516 + 17 * D.shortDefect ≤ 4 * (0.371 + D.shortMargin / 8)
```

### `PhyslibColdAtoms.Scattering.StripDesign.observedLaw`

The same unconditioned mixed readout at any flight time. The source
and pulse hypotheses suffice to define it before bounding the score.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.observedLaw (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def observedLaw (a : KickSetting 0) (b : KickSetting (Real.pi / 2))
    (c : KickSetting (3 * Real.pi / 4)) (d : KickSetting (5 * Real.pi / 4)) : BellLaw :=
  D.selection.mixedBellLaw (sphereMeasurement D.time g) ν a b c d
    (hs.mono fun _ h => D.overlap h) (D.full_weight hg).1
```

### `PhyslibColdAtoms.Scattering.StripDesign.presetLaw`

The two calibrated pulses scanned at the four preset phases.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.presetLaw (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def presetLaw : BellLaw :=
  D.observedLaw ν hs hg (p.scan 0) (p.scan (Real.pi / 2))
    (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
```

### `PhyslibColdAtoms.Scattering.StripDesign.presetLaw_eq`

Where both estimates apply, the two analyses have identical records.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.presetLaw_eq (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) (he : D.Eligible) :
  D.presetLaw ν p q hs hg = D.scanLaw ν p q he hs hg
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `he : D.Eligible`

### `PhyslibColdAtoms.Scattering.StripDesign.short_joint`

Joint admission on the mixed source before independent detector loss.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_joint (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6) :
  D.shortFloor ≤ D.jointFraction ν (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6`

### `PhyslibColdAtoms.Scattering.StripDesign.short_bell`

Every incident pair enters this estimate, whatever the two
filters and the detectors record.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_bell (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6)
  (hz : 0 ≤ D.shortMargin) : 2 + D.shortExcess ≤ (D.presetLaw ν p q hs hg).chsh
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6`
- `hz : 0 ≤ D.shortMargin`

### `PhyslibColdAtoms.Scattering.StripDesign.short_scores`

The short-flight bounds on the score and fourth correlation use
the same fraction of pairs seen by at least one filter.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_scores (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6) {z v : ℝ}
  (hz : 0 ≤ z) (hm : z ≤ D.shortMargin) (hr : 1.516 + 17 * D.shortDefect ≤ 4 * (v + z / 8)) :
  have Q := D.presetLaw ν p q hs hg;
  have u := D.selection.fraction (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ν;
  D.shortFloor ≤ u ∧
    2 + z * u ≤ Q.chsh ∧
      1 - 4 * (v + z / 8) * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6`
- `hz : 0 ≤ z`
- `hm : z ≤ D.shortMargin`
- `hr : 1.516 + 17 * D.shortDefect ≤ 4 * (v + z / 8)`

### `PhyslibColdAtoms.Scattering.StripDesign.short_test_of_bounds`

Use a common bet, count and moment allowance whenever they fit all
the designs under consideration. The actual time is fixed for the run.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_test_of_bounds
  (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ}
  (he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6) {z v b : ℝ}
  (hz : 0 ≤ z) (hm : z ≤ D.shortMargin) (hv : 0 ≤ v)
  (hr : 1.516 + 17 * D.shortDefect ≤ 4 * (v + z / 8)) (hb : 0 < b) (hu : b < 1)
  (hbv : 16 * b * v ≤ z) (hn : 6 ≤ ↑n * b ^ 2 * (v * D.shortFloor)) :
  L.ControlsErrors (D.presetLaw ν p q hs hg) (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `he : PhyslibColdAtoms.Scattering.StripDesign.flightCost D.width D.share ≤ 8e-6`
- `hz : 0 ≤ z`
- `hm : z ≤ D.shortMargin`
- `hv : 0 ≤ v`
- `hr : 1.516 + 17 * D.shortDefect ≤ 4 * (v + z / 8)`
- `hb : 0 < b`
- `hu : b < 1`
- `hbv : 16 * b * v ≤ z`
- `hn : 6 ≤ ↑n * b ^ 2 * (v * D.shortFloor)`

### `PhyslibColdAtoms.Scattering.StripDesign.short_test`

Both testing errors are at most 1/20 at the prescribed count or any
larger count selected in advance.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_test (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} (H : D.Ready)
  (hn : 1536 ≤ ↑n * D.shortRate) :
  L.ControlsErrors (D.presetLaw ν p q hs hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject D.shortBet n)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `H : D.Ready`
- `hn : 1536 ≤ ↑n * D.shortRate`
