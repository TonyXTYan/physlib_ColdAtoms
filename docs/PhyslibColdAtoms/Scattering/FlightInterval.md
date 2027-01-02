# One fixed filter and test for a range of flight times

Module `PhyslibColdAtoms.Scattering.FlightInterval`, source [`PhyslibColdAtoms/Scattering/FlightInterval.lean`](../../../PhyslibColdAtoms/Scattering/FlightInterval.lean).

## Overview

With a single strip filling the detuning interval, changing the time t
changes its phase half-width t/320000. The filter in momentum space,
the permitted total momentum box, the four phases, the bet and the
number of pairs can all stay fixed. At every time between 7500 and
10000, 800 billion incident pairs suffice. The CHSH excess remains
above 10⁻⁸.

## Key results

* `StripDesign.full_selection` identifies the same laboratory filter
  at every full-coverage design.
* `StripDesign.full_allowed` keeps the source restriction unchanged.
* `StripDesign.interval_run` uses the same observed filter, test and
  source condition for every fixed time in the interval.

## Hypotheses

One fixed time throughout a run, possibly unknown. Time variation
between trials is outside this result. Use the common relative shell within 10⁻⁹
in L², unit masses and hard sphere, ℏ = 1, fixed coherent filters and
the fixed momentum kick with a common calibration per arm.
Square pulses on the full ladders, no further interaction or emission,
independent 85% detection and no postselection. Fix the test and count
before collecting independent identically distributed records with
uniform independent settings under either hypothesis.

### `PhyslibColdAtoms.Scattering.StripDesign.full_selection`

A single strip filling the detuning interval has the same physical
labels whatever phase width and flight time realise it.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.full_selection (D : PhyslibColdAtoms.Scattering.StripDesign)
  (h : D.share = 1) : D.selection = PhyslibColdAtoms.Scattering.StripDesign.short.selection
```

Hypotheses:

- `h : D.share = 1`

### `PhyslibColdAtoms.Scattering.StripDesign.full_allowed`

Full coverage also fixes the source tolerance without a rescaling
of the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.full_allowed (D : PhyslibColdAtoms.Scattering.StripDesign)
  (h : D.share = 1) {s : PhyslibColdAtoms.Scattering.Space3} :
  D.Allowed s ↔ PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s
```

Hypotheses:

- `h : D.share = 1`

### `PhyslibColdAtoms.Scattering.StripDesign.atTime`

Single full-width strip at a time in the robustness interval.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.atTime (t : ℝ) (ht : t ∈ Set.Icc 7500 10000) :
  PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def atTime (t : ℝ) (ht : t ∈ Icc 7500 10000) : StripDesign where
  time := t
  width := t / 320000
  radius := 0
  positive := by linarith only [ht.1]
  narrow := by linarith only [ht.2]
  fits := by simp
```

### `PhyslibColdAtoms.Scattering.StripDesign.atTime_share`

Every time in the interval has full coverage.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.atTime_share (t : ℝ) (ht : t ∈ Set.Icc 7500 10000) :
  (PhyslibColdAtoms.Scattering.StripDesign.atTime t ht).share = 1
```

Hypotheses:

- `ht : t ∈ Set.Icc 7500 10000`

### `PhyslibColdAtoms.Scattering.StripDesign.timedLaw`

The detector law with the physical filters fixed at the optimum
and the incident state measured at the given time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.timedLaw
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) (t : ℝ)
  (ht : t ∈ Set.Icc 7500 10000) : PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def timedLaw (t : ℝ) (ht : t ∈ Icc 7500 10000) : BellLaw :=
  short.selection.mixedBellLaw (sphereMeasurement t g) ν
    (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    (hs.mono fun _ h => short.overlap h) ((atTime t ht).full_weight hg).1
```

### `PhyslibColdAtoms.Scattering.StripDesign.timed_eq`

The fixed filter and the equivalent time-dependent description
produce the same law of all nine detector cells.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.timed_eq
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) (t : ℝ)
  (ht : t ∈ Set.Icc 7500 10000)
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      (PhyslibColdAtoms.Scattering.StripDesign.atTime t ht).Allowed s) :
  PhyslibColdAtoms.Scattering.StripDesign.timedLaw ν p q hs hg t ht =
    (PhyslibColdAtoms.Scattering.StripDesign.atTime t ht).presetLaw ν p q hs' hg
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `ht : t ∈ Set.Icc 7500 10000`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, (PhyslibColdAtoms.Scattering.StripDesign.atTime t ht).Allowed s`

### `PhyslibColdAtoms.Scattering.StripDesign.interval_run`

A single preselected test for any fixed time in the entire interval.
No phase setting, bet or filter uses the value of the time.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.interval_run
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {t : ℝ} (ht : t ∈ Set.Icc 7500 10000) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.timedLaw ν p q hs hg t ht;
  13975e-11 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement t g) ∧
    2 + 1 / 10 ^ 8 < Q.chsh ∧
      L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 1205e-5 800000000000)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `ht : t ∈ Set.Icc 7500 10000`
