# The sign test under uncertain flight times and widths

Module `PhyslibColdAtoms.Scattering.SignTiming`, source [`PhyslibColdAtoms/Scattering/SignTiming.lean`](../../../PhyslibColdAtoms/Scattering/SignTiming.lean).

## Overview

Keep the filters fixed. A full-width run needs 335,713,353,881 pairs
with one pulse calibration per arm or 616,115,398,312 with a separate
calibration for each setting. The time may be fixed anywhere in the
interval or redrawn independently on every pair. A single count covers
any fixed width from 96% to 100% of full width. For a known width the
count can be scaled by its reciprocal.

## Key results

* `StripDesign.sign_window` and `StripDesign.sign_window_separate`
  allow a fixed but unknown time.
* `StripDesign.sign_jitter_scaled` and `StripDesign.sign_jitter_scaled_separate`
  give the inverse-width budgets for a random flight time.
* `StripDesign.sign_jitter` and `StripDesign.sign_jitter_separate`
  give the full-width counts.
* `StripDesign.sign_tolerant` and `StripDesign.sign_tolerant_separate`
  allow a width uncertainty of 4%.
* `StripDesign.uniform_sign_example` uses continuous distributions for
  both time and total momentum.

## Hypotheses

Draw the time on [1000,2000] independently of the settings and source
with one common law. Exclude serial drift. Use distinguishable unit
masses, a unit hard sphere, ℏ = 1, a common relative input within 10⁻⁹
in L² of the shell and the allowed momentum box for the chosen width.
The coherent filters and calibrated square pulses act on the full ladders
without subsequent collisions or emission. Detection is independently
85% efficient. Choose the test and incident count before data collection.
Use independent, identically distributed pairs with independent fair
settings under the alternative and every local null. All records count.

### `PhyslibColdAtoms.Scattering.StripDesign.sign_window`

Use one full-width strip at any fixed time in the interval.
The calibration on each arm is shared by the two settings.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_window
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {t : ℝ}
  (ht : t ∈ PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ht ν p q hs' hg;
  2 + 10458e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 335713353881)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `ht : t ∈ PhyslibColdAtoms.Scattering.StripDesign.InWindow`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_window_separate`

Full width and a fixed time, allowing four distinct calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_window_separate
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {t : ℝ}
  (ht : t ∈ PhyslibColdAtoms.Scattering.StripDesign.InWindow) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.short.independentLaw ht ν hs' hg a b c d;
  2 + 8205e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 616115398312)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `ht : t ∈ PhyslibColdAtoms.Scattering.StripDesign.InWindow`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_jitter_scaled`

For one calibration per arm, the required count scales inversely
with the fraction of the available width used.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_jitter_scaled
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hu : 0.96 ≤ D.share)
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) {n : ℕ} (hn : 335713353881 ≤ ↑n * D.share) :
  have Q :=
    D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4));
  2 + 10458e-12 * D.share < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject n)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : 335713353881 ≤ ↑n * D.share`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_jitter_scaled_separate`

Inverse-width rule with a separate calibration for each setting.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_jitter_scaled_separate
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hu : 0.96 ≤ D.share)
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ}
  (hn : 616115398312 ≤ ↑n * D.share) :
  have Q := D.jitterLaw μ ν hs hg a b c d;
  2 + 8205e-12 * D.share < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject n)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : 616115398312 ≤ ↑n * D.share`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_jitter`

A random, unobserved time at full width with shared calibration.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_jitter
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) :
  have Q :=
    PhyslibColdAtoms.Scattering.StripDesign.short.jitterLaw μ ν hs' hg (p.scan 0)
      (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4));
  2 + 10458e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 335713353881)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_jitter_separate`

Full width and a random time with four fixed calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_jitter_separate
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.short.jitterLaw μ ν hs' hg a b c d;
  2 + 8205e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 616115398312)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_tolerant`

One count for all permitted widths with shared calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_tolerant (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share)
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) :
  have Q :=
    D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4));
  2 + 10039e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 349701410293)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.sign_tolerant_separate`

One count for all permitted widths with separate calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_tolerant_separate
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hu : 0.96 ≤ D.share)
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := D.jitterLaw μ ν hs hg a b c d;
  2 + 78768e-13 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 641786873242)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.uniform_sign_example`

The exact shell and nominal pulses with uniform time and the
continuous momentum source realise the shared-calibration example.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.uniform_sign_example
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q :=
    PhyslibColdAtoms.Scattering.StripDesign.short.jitterLaw
      PhyslibColdAtoms.Scattering.StripDesign.uniformTime
      PhyslibColdAtoms.Scattering.StripDesign.short.source ⋯ ⋯
      (PhyslibColdAtoms.Scattering.KickSetting.nominal 0)
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (Real.pi / 2))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (3 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (5 * Real.pi / 4));
  2 + 10458e-12 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject 335713353881)
```

Hypotheses:

- `hl : L.IsLocal`
