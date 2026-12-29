# Bell violation with a distribution of total momenta

Module `PhyslibColdAtoms.Scattering.MixedBell`, source [`PhyslibColdAtoms/Scattering/MixedBell.lean`](../../../PhyslibColdAtoms/Scattering/MixedBell.lean).

## Overview

The source chooses a sector of total momentum 2s. Each station sees
only its own atom. The bounds use the fraction seen by either filter,
so the same estimates control the mean violation and the frequency of
unequal scores. The zero-spread law recovers the original experiment.

## Key results

* `KickSelection.mixed_zero` recovers every cell at zero spread.
* `KickSelection.movingCentral` gives S > 2 + 7.4 × 10⁻¹⁵ for a single
  strip throughout the original flight interval.
* `KickSelection.movingStrips` gives S > 2 + 8.5 × 10⁻¹² at time 10⁹
  with all 901 strips, including every rejected and one-sided trial.

## Hypotheses

A setting-independent probability law of half total momentum supported
in the sheared box of `SmallBoost`. Each sector has the same correlated
relative input to within a common preparation error of 10⁻⁹ in L².
One distinguishable pair of unit masses, ℏ = 1 and a unit hard sphere.
The coherent filters precede independent calibrated square pulses.
After the flight there is no further interaction or spontaneous emission.
Independent detection on each arm is 85% efficient.

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_zero`

Exactly the stationary detector law when the source puts all
its mass at zero total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_zero (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β) :
  S.mixedTable x a b (MeasureTheory.Measure.dirac 0) = S.table a b x
```

### `PhyslibColdAtoms.Scattering.KickSelection.fraction`

Probability of admission on at least one side before detection.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.fraction (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def fraction : ℝ := ∫ s, S.seen s x / ‖x‖ ^ 2 ∂ν
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_seen_fraction`

The sector admission fraction has a well-defined average.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_seen_fraction
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  MeasureTheory.Integrable (fun s => S.seen s x / ‖x‖ ^ 2) ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_excess`

A uniform bound per unit of weight seen on either arm survives
averaging without measuring the sector or adapting the pulse settings.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_excess
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) {p z : ℝ}
  (h :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      p ≤ S.seen s x / ‖x‖ ^ 2 ∧ 2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d) :
  p ≤ S.fraction x ν ∧ 2 + z * S.fraction x ν ≤ S.mixedCHSH x ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`
- `h : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, p ≤ S.seen s x / ‖x‖ ^ 2 ∧ 2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d`

### `PhyslibColdAtoms.Scattering.KickSelection.central_mixed_excess`

The single-strip admission probability and excess per seen pair.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_mixed_excess
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} {t : ℝ} (ht : 100000000 ≤ t)
  (hu : t ≤ 1000000000) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  303 / 10 ^ 15 ≤ PhyslibColdAtoms.Scattering.KickSelection.central.fraction y ν ∧
    2 + 246e-4 * PhyslibColdAtoms.Scattering.KickSelection.central.fraction y ν ≤
      PhyslibColdAtoms.Scattering.KickSelection.central.mixedCHSH y ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_mixed_excess`

The 901-strip admission probability and excess per seen pair.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_mixed_excess
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have y := PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g;
  276 / 10 ^ 12 ≤ PhyslibColdAtoms.Scattering.KickSelection.strips.fraction y ν ∧
    2 + 31e-3 * PhyslibColdAtoms.Scattering.KickSelection.strips.fraction y ν ≤
      PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH y ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.movingCentral`

One strip at any fixed flight time in the closed interval.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.movingCentral
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable} {t : ℝ} (ht : 100000000 ≤ t)
  (hu : t ≤ 1000000000) (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  2 + 74 / 10 ^ 16 <
    PhyslibColdAtoms.Scattering.KickSelection.central.mixedCHSH
      (PhyslibColdAtoms.Scattering.sphereMeasurement t g) ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `ht : 100000000 ≤ t`
- `hu : t ≤ 1000000000`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.KickSelection.movingStrips`

The 901-strip design at time 10⁹ accounts for one-sided
rejection and never conditions the score on acceptance.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.movingStrips
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s)
  (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4))
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  2 + 85 / 10 ^ 13 <
    PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH
      (PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000 g) ν a b c d
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.SmallBoost s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
