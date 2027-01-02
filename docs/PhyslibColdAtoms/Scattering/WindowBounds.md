# Uniform score bounds through the earlier time interval

Module `PhyslibColdAtoms.Scattering.WindowBounds`, source [`PhyslibColdAtoms/Scattering/WindowBounds.lean`](../../../PhyslibColdAtoms/Scattering/WindowBounds.lean).

## Overview

The same laboratory filters and the same test can be used throughout
the interval from time 1000 to time 2000. With one calibration per arm
the CHSH excess per pair seen by either side reaches 0.07451. Four
separate calibrations still give 0.05846. The associated bounds on
the fourth correlation allow the use of a single product multiplier
even when the distribution of the flight time is unknown.

## Key results

* `StripDesign.window_scores` controls one scan of two calibrated pulses.
* `StripDesign.separate_scores` allows a different fixed drive and phase
  error for each setting.
* `StripDesign.window_separate` certifies 1.34 trillion pairs under
  separate calibrations at any fixed time in the interval.

## Hypotheses

Unit masses, unit sphere and ℏ = 1. The common relative preparation
lies within 10⁻⁹ in L² of the correlated shell. The setting-independent
source obeys the single-strip momentum bounds at the chosen physical
width, from 96% to 100% of maximum. Fixed coherent
filters, full-ladder square pulses with no other interaction or emission
and independent 85% detection. The fixed test assumes independent
identically distributed trials and independent fair settings under
both hypotheses, with a local hidden-variable null. Every pair counts.

### `PhyslibColdAtoms.Scattering.StripDesign.independentLaw`

Observed law for four fixed calibrations, with the same physical
filter whatever the flight time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.independentLaw (D : PhyslibColdAtoms.Scattering.StripDesign)
  {t : ℝ} (ht : t ∈ Set.Icc 1000 2000)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def independentLaw : BellLaw :=
  D.selection.mixedBellLaw (sphereMeasurement t g) ν a b c d
    (hs.mono fun _ h => D.overlap h) ((earlyAt t ht).full_weight hg).1
```

### `PhyslibColdAtoms.Scattering.StripDesign.window_scores`

Uniform lower bounds on the score and fourth correlation. The
same u controls both before averaging over possible flight times.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.window_scores (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share) {t : ℝ} (ht : t ∈ Set.Icc 1000 2000)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) :
  have Q :=
    D.independentLaw ht ν hs hg (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4));
  ∃ u,
    140359e-12 * D.share ≤ u ∧
      2 + 7451e-5 * u ≤ Q.chsh ∧
        1 - 1.5161411 * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `ht : t ∈ Set.Icc 1000 2000`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.separate_scores`

Bounds for any four permitted pulse calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.separate_scores
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hu : 0.96 ≤ D.share) {t : ℝ}
  (ht : t ∈ Set.Icc 1000 2000) (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  have Q := D.independentLaw ht ν hs hg a b c d;
  ∃ u,
    140359e-12 * D.share ≤ u ∧
      2 + 5846e-5 * u ≤ Q.chsh ∧
        1 - 1.7 * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `ht : t ∈ Set.Icc 1000 2000`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.shared_test`

The same multiplier applies to narrower strips by increasing the
number of trials inversely with the fraction of the interval covered.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.shared_test (D : PhyslibColdAtoms.Scattering.StripDesign)
  (Q L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ}
  (hn : 729500000000 ≤ ↑n * D.share)
  (h :
    ∃ u,
      140359e-12 * D.share ≤ u ∧
        2 + 7451e-5 * u ≤ Q.chsh ∧
          1 - 1.5161411 * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)) :
  2 + 10458e-12 * D.share < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1259e-5 n)
```

Hypotheses:

- `hl : L.IsLocal`
- `hn : 729500000000 ≤ ↑n * D.share`
- `h : ∃ u, 140359e-12 * D.share ≤ u ∧ 2 + 7451e-5 * u ≤ Q.chsh ∧ 1 - 1.5161411 * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)`

### `PhyslibColdAtoms.Scattering.StripDesign.independent_test`

The analogous inverse-width rule with separate calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.independent_test
  (D : PhyslibColdAtoms.Scattering.StripDesign) (Q L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) {n : ℕ} (hn : 1340000000000 ≤ ↑n * D.share)
  (h :
    ∃ u,
      140359e-12 * D.share ≤ u ∧
        2 + 5846e-5 * u ≤ Q.chsh ∧
          1 - 1.7 * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)) :
  2 + 8205e-12 * D.share < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 874e-5 n)
```

Hypotheses:

- `hl : L.IsLocal`
- `hn : 1340000000000 ≤ ↑n * D.share`
- `h : ∃ u, 140359e-12 * D.share ≤ u ∧ 2 + 5846e-5 * u ≤ Q.chsh ∧ 1 - 1.7 * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)`

### `PhyslibColdAtoms.Scattering.StripDesign.window_separate`

Allow four separate calibrations throughout the interval at full width.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.window_separate {t : ℝ} (ht : t ∈ Set.Icc 1000 2000)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.short.independentLaw ht ν hs' hg a b c d;
  2 + 8205e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 874e-5 1340000000000)
```

Hypotheses:

- `ht : t ∈ Set.Icc 1000 2000`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hl : L.IsLocal`
