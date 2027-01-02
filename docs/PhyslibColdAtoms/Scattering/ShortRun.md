# One full strip at time 8000

Module `PhyslibColdAtoms.Scattering.ShortRun`, source [`PhyslibColdAtoms/Scattering/ShortRun.lean`](../../../PhyslibColdAtoms/Scattering/ShortRun.lean).

## Overview

At time 8000 a single strip of phase half-width 0.025 fills the
detuning range. Its full physical width is 1/80000 in the sheared
coordinate. Both local filters pass on at least 1.3975 × 10⁻⁷ of the
pairs. Even counting all rejections and misses the CHSH excess is
above 10⁻⁸. A preselected sample of 784,865,843,860 pairs suffices
with one calibration per arm.

## Key results

* `StripDesign.short_geometry` gives the physical shear tolerance and
  compares the uniform source to the original 901-strip example.
* `StripDesign.short_run` combines admission, CHSH and both errors.
* `StripDesign.least_count` compares the sufficient-count rules for
  long flights and for localised flight error.
* `StripDesign.short_separate` allows four separate fixed calibrations.

## Hypotheses

One distinguishable pair of unit masses, unit hard sphere, ℏ = 1.
The relative input is common to all sectors and within 10⁻⁹ in L² of
the correlated shell. Both coherent filters are fixed in advance.
The setting-independent total momentum law satisfies the stated box
constraints. The full square-pulse ladders have no further interaction
or spontaneous emission. Detection is independently 85% efficient.
Fix one count and test before sampling. Both hypotheses have independent
identically distributed records with independent uniform settings.
The null is a local hidden-variable model. The least count is specific
to the analytic rules compared here and gives no production rate.

### `PhyslibColdAtoms.Scattering.StripDesign.short_geometry`

The short strip admits 312,500 times the original shear in total
momentum. The uniform source puts exactly 1/312500 of its mass inside
the old box, with all three components still random.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_geometry :
  4 * PhyslibColdAtoms.Scattering.StripDesign.short.width /
        PhyslibColdAtoms.Scattering.StripDesign.short.time =
      1 / 80000 ∧
    PhyslibColdAtoms.Scattering.StripDesign.short.tolerance = 1 / 80000000 ∧
      PhyslibColdAtoms.Scattering.StripDesign.short.tolerance =
          312500 * PhyslibColdAtoms.Scattering.StripDesign.baseline.tolerance ∧
        PhyslibColdAtoms.Scattering.StripDesign.short.source.real
            PhyslibColdAtoms.Scattering.boostBox =
          1 / 312500
```

### `PhyslibColdAtoms.Scattering.StripDesign.short_ready`

The optimum satisfies every analytic hypothesis needed for the test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_ready :
  PhyslibColdAtoms.Scattering.StripDesign.short.Ready
```

### `PhyslibColdAtoms.Scattering.StripDesign.short_parameters`

Rational performance bounds and product multiplier before rounding.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_parameters :
  PhyslibColdAtoms.Scattering.StripDesign.short.shortFloor = 13975e-11 ∧
    PhyslibColdAtoms.Scattering.StripDesign.short.shortExcess = 1007304458225e-20 ∧
      PhyslibColdAtoms.Scattering.StripDesign.short.shortBet = 72079031 / 5936000000
```

### `PhyslibColdAtoms.Scattering.StripDesign.least_count`

The smallest integer satisfying either analytic trial rule, among
designs meeting the corresponding hypotheses. The witness is the
single strip at time 8000.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.least_count :
  IsLeast {n | ∃ D, D.Eligible ∧ 1536 ≤ ↑n * D.rate ∨ D.Ready ∧ 1536 ≤ ↑n * D.shortRate}
    784865843860
```

### `PhyslibColdAtoms.Scattering.StripDesign.long_excess_lt`

The guaranteed excess at time 8000 exceeds even the best result of
the long-flight rule. This compares bounds on the same Bell score.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.long_excess_lt (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ht : 100000000 ≤ D.time) : D.excess < PhyslibColdAtoms.Scattering.StripDesign.short.shortExcess
```

Hypotheses:

- `ht : 100000000 ≤ D.time`

### `PhyslibColdAtoms.Scattering.StripDesign.short_run`

The joint fraction, excess per incident pair and fixed-count test
all refer to the same mixture. The bet is given as an exact fraction.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_run
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.short.presetLaw ν p q hs hg;
  13975e-11 ≤
      PhyslibColdAtoms.Scattering.StripDesign.short.jointFraction ν
        (PhyslibColdAtoms.Scattering.sphereMeasurement 8000 g) ∧
    2 + 1007304458225e-20 ≤ Q.chsh ∧
      L.ControlsErrors Q
        (PhyslibColdAtoms.Scattering.BellLaw.productReject (72079031 / 5936000000) 784865843860)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.short_example`

A concrete continuous source and the exact shell realise the result
with both drives at nominal calibration.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_example (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) :
  have Q :=
    PhyslibColdAtoms.Scattering.StripDesign.short.presetLaw
      PhyslibColdAtoms.Scattering.StripDesign.short.source
      (PhyslibColdAtoms.Scattering.KickSetting.nominal 0)
      (PhyslibColdAtoms.Scattering.KickSetting.nominal 0) ⋯ ⋯;
  2 + 1 / 10 ^ 8 < Q.chsh ∧
    L.ControlsErrors Q
      (PhyslibColdAtoms.Scattering.BellLaw.productReject (72079031 / 5936000000) 784865843860)
```

Hypotheses:

- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.StripDesign.short_separate`

For the same filter and time, tolerate a different fixed error for
each setting. Here 1.4 trillion incident pairs suffice.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.short_separate
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  have Q := PhyslibColdAtoms.Scattering.StripDesign.short.observedLaw ν hs hg a b c d;
  2 + 801e-11 < Q.chsh ∧
    L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject 857e-5 1400000000000)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
