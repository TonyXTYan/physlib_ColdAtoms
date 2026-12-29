# A fixed test for a random flight time

Module `PhyslibColdAtoms.Scattering.TimeVariation`, source [`PhyslibColdAtoms/Scattering/TimeVariation.lean`](../../../PhyslibColdAtoms/Scattering/TimeVariation.lean).

## Overview

Draw a fresh time from the same distribution on [1000,2000] for
each incident pair, independently of the phase settings. There is no
need to observe that time. Four setting combinations and nine outcomes
are averaged with the same weights. A single test with multiplier
0.01259 and 730 billion pairs suffices for a shared calibration on
each side. With four separate calibrations use multiplier 0.00874
and 1.34 trillion pairs. These counts use the full physical width.
If a fixed strip covers between 96% and 100% of the interval, 760
billion pairs suffice with shared calibration. A narrower strip needs
a proportionately tighter bound on the source shear.

## Key results

* `StripDesign.jitterLaw` averages the observed records over time.
* `StripDesign.jitter_scaled` allows a fixed physical width down to 96%.
* `StripDesign.jitter_tolerant` gives one test across this width range.
* `StripDesign.jitter_run` certifies the shared-calibration test.
* `StripDesign.jitter_separate` allows a different calibration per setting.
* `StripDesign.uniform_time_example` gives continuous distributions of
  both time and total momentum.

## Hypotheses

Independent identically distributed trials with independent fair
settings, a prespecified test and count, and a local hidden-variable
null. Under the alternative use the same law on [1000,2000] on each
trial, independent of the source and settings. Use one distinguishable
pair of unit masses, unit hard sphere, ℏ = 1 and a common correlated
relative input within 10⁻⁹ in L² of the shell. The fixed physical filters
are coherent, the source is supported in the box for the chosen width and square pulses
drive the full ladders without further interactions or emission. Detection
is independently 85% efficient and every incident pair counts. Serially
correlated clock drift is outside the model.

### `PhyslibColdAtoms.Scattering.StripDesign.InWindow`

Interval of possible flight times.

```lean
abbrev PhyslibColdAtoms.Scattering.StripDesign.InWindow : Set ℝ
```

Definition:

```lean
abbrev InWindow := Icc (1000 : ℝ) 2000
```

### `PhyslibColdAtoms.Scattering.StripDesign.jitterLaw`

The conditional laws for all four settings share the same random
time distribution. Average every record, including double misses.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.jitterLaw (D : PhyslibColdAtoms.Scattering.StripDesign)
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
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def jitterLaw : BellLaw :=
  mixture μ (fun t => D.independentLaw t.2 ν hs hg a b c d)
    (measurable_record D μ ν hs hg a b c d)
```

### `PhyslibColdAtoms.Scattering.StripDesign.jitter_scaled`

The number of trials need only increase in inverse proportion to
the coverage of the strip. The time distribution can be unknown.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.jitter_scaled (D : PhyslibColdAtoms.Scattering.StripDesign)
  (hu : 0.96 ≤ D.share)
  (μ : MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow)
  [MeasureTheory.IsProbabilityMeasure μ]
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) {n : ℕ} (hn : 729500000000 ≤ ↑n * D.share) :
  have Q :=
    D.jitterLaw μ ν hs hg (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4));
  2 + 10458e-12 * D.share < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1259e-5 n)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : 729500000000 ≤ ↑n * D.share`

### `PhyslibColdAtoms.Scattering.StripDesign.jitter_tolerant`

Fixed count and excess bound even when both the flight time law
and the fixed physical width are unknown within their respective limits.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.jitter_tolerant
  (D : PhyslibColdAtoms.Scattering.StripDesign) (hu : 0.96 ≤ D.share)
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
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1259e-5 760000000000)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.jitter_scaled_separate`

Inverse-width count rule for four separate calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.jitter_scaled_separate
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
  (hn : 1340000000000 ≤ ↑n * D.share) :
  have Q := D.jitterLaw μ ν hs hg a b c d;
  2 + 8205e-12 * D.share < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 874e-5 n)
```

Hypotheses:

- `hu : 0.96 ≤ D.share`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : 1340000000000 ≤ ↑n * D.share`

### `PhyslibColdAtoms.Scattering.StripDesign.jitter_run`

Full width with a common calibration and an unobserved time
drawn independently on each pair.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.jitter_run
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
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1259e-5 730000000000)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.jitter_separate`

The same time uncertainty permits four separate calibrations.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.jitter_separate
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
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 874e-5 1340000000000)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.stretch`

A linear map carrying the unit interval to the allowed flight interval.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.stretch (u : ↑unitInterval) :
  ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow
```

Definition:

```lean
def stretch (u : unitInterval) : ↥InWindow :=
  ⟨1000 + 1000 * (u : ℝ), by
    constructor
    · linarith only [u.2.1]
    · linarith only [u.2.2]⟩
```

### `PhyslibColdAtoms.Scattering.StripDesign.uniformTime`

Uniform flight time from 1000 to 2000.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.uniformTime :
  MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.StripDesign.InWindow
```

Definition:

```lean
def uniformTime : Measure ↥InWindow := Measure.map stretch volume
```

### `PhyslibColdAtoms.Scattering.StripDesign.instIsProbabilityMeasureElemRealInWindowUniformTime`

Stretching the uniform measure on the unit interval preserves its total mass.

```lean
instance PhyslibColdAtoms.Scattering.StripDesign.instIsProbabilityMeasureElemRealInWindowUniformTime :
  MeasureTheory.IsProbabilityMeasure PhyslibColdAtoms.Scattering.StripDesign.uniformTime
```

### `PhyslibColdAtoms.Scattering.StripDesign.uniform_time_example`

Both the time and all three directions of the total momentum can
be random, with the same guarantee as for a fixed unknown time.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.uniform_time_example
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
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1259e-5 730000000000)
```

Hypotheses:

- `hl : L.IsLocal`
