# A fixed physical filter for earlier flights

Module `PhyslibColdAtoms.Scattering.RapidWindow`, source [`PhyslibColdAtoms/Scattering/RapidWindow.lean`](../../../PhyslibColdAtoms/Scattering/RapidWindow.lean).

## Overview

For any flight time between 1000 and 2000 a single full strip has the
same laboratory width and admits the same source box. The phase half-width
is t/320000. One common set of parameters covers the entire interval
by using the largest flight error at 1000 and the widest phase interval
at 2000.

## Key results

* `StripDesign.early_filter` identifies the fixed laboratory filter.
* `StripDesign.early_cost` tests rational bounds on the cost without
  evaluating any square root numerically.
* `StripDesign.wideEstimate` covers strips between 96% and 100% of full width.
* `StripDesign.windowEstimate` gives a common budget at full width.
* `StripDesign.earlyLaw` records the nine outcomes at the four settings.

## Hypotheses

Time in [1000,2000], unit masses and sphere radius, ℏ = 1.
A single coherent strip, the common relative preparation within
10⁻⁹ in L² of the correlated shell and any distribution of half total
momentum supported in the box for the chosen width. Square pulses scan two
phases on each arm with fixed calibration per arm, full ladders, no
further interaction or emission, and independent 85% detection.

### `PhyslibColdAtoms.Scattering.StripDesign.earlyAt`

One strip filling the detuning interval at the indicated earlier time.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.earlyAt (t : ℝ) (ht : t ∈ Set.Icc 1000 2000) :
  PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def earlyAt (t : ℝ) (ht : t ∈ Icc 1000 2000) : StripDesign where
  time := t
  width := t / 320000
  radius := 0
  positive := by linarith only [ht.1]
  narrow := by linarith only [ht.2]
  fits := by simp
```

### `PhyslibColdAtoms.Scattering.StripDesign.early_share`

The first-input volume is 5 × 10⁻⁹ throughout the time interval.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.early_share {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) :
  (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).share = 1
```

Hypotheses:

- `ht : t ∈ Set.Icc 1000 2000`

### `PhyslibColdAtoms.Scattering.StripDesign.early_filter`

Both local selections preserve their physical dimensions as the
flight time changes. The admissible half total momenta also agree.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.early_filter {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) :
  (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).selection =
      PhyslibColdAtoms.Scattering.StripDesign.short.selection ∧
    ∀ (s : PhyslibColdAtoms.Scattering.Space3),
      (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).Allowed s ↔
        PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s
```

Hypotheses:

- `ht : t ∈ Set.Icc 1000 2000`

### `PhyslibColdAtoms.Scattering.StripDesign.early_cost`

To check a rational cost x, bound the cross term of the two root
errors by squaring a nonnegative difference. A smaller positive time
can be used to establish the same bound at every later time in range.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.early_cost {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) {a x : ℝ}
  (hp : 0 < a) (ha : a ≤ t) (hs : 0 ≤ x - 33280000000000 / a ^ 7 - 2 / 10 ^ 10)
  (hc :
    4 * (33280000000000 / a ^ 7) * (2 / 10 ^ 10) ≤ (x - 33280000000000 / a ^ 7 - 2 / 10 ^ 10) ^ 2) :
  (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).rapid.cost ≤ x
```

Hypotheses:

- `ht : t ∈ Set.Icc 1000 2000`
- `hp : 0 < a`
- `ha : a ≤ t`
- `hs : 0 ≤ x - 33280000000000 / a ^ 7 - 2 / 10 ^ 10`
- `hc : 4 * (33280000000000 / a ^ 7) * (2 / 10 ^ 10) ≤ (x - 33280000000000 / a ^ 7 - 2 / 10 ^ 10) ^ 2`

### `PhyslibColdAtoms.Scattering.StripDesign.wide_cost`

For a strip covering at least 96% of the detuning interval, the
local allowance increases by a factor of at most 25/24 compared with
the full strip at the same time.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.wide_cost (D : PhyslibColdAtoms.Scattering.StripDesign)
  (h : D.time ∈ Set.Icc 1000 2000) (hu : 0.96 ≤ D.share) : D.rapid.cost ≤ 4025e-11
```

Hypotheses:

- `h : D.time ∈ Set.Icc 1000 2000`
- `hu : 0.96 ≤ D.share`

### `PhyslibColdAtoms.Scattering.StripDesign.wideEstimate`

Common coefficients for the whole range of nearly full strips.
The same four error parameters and the same product multiplier work
at every time from 1000 to 2000.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.wideEstimate (D : PhyslibColdAtoms.Scattering.StripDesign)
  (h : D.time ∈ Set.Icc 1000 2000) (hu : 0.96 ≤ D.share) : D.Tuned D.rapid
```

Definition:

```lean
def wideEstimate (D : StripDesign) (h : D.time ∈ Icc 1000 2000)
    (hu : 0.96 ≤ D.share) : Tuned D D.rapid where
  T := 1.91169
  δ := 0.0000083
  ρ := 0.00631
  z := 0.07451
  v := 0.07451 / (16 * 0.01259)
  T_pos := by norm_num
  defect := by norm_num
  single := by norm_num
  margin := by norm_num
  moment := (min_le_right _ _).trans (by norm_num)
  weight := by
    refine ⟨7000, by norm_num, ?_⟩
    linarith only [D.wide_cost h hu]
  mismatch := by
    refine ⟨12, by norm_num, ?_⟩
    have hw : D.width ≤ 0.00625 := by linarith only [D.width_le, h.2]
    linarith only [D.wide_cost h hu, hw, pow_le_pow_left₀ D.positive.le hw 2]
  solo := by
    refine ⟨400, by norm_num, ?_⟩
    linarith only [D.wide_cost h hu]
  scan := ⟨0.00204, by norm_num, by norm_num⟩
```

### `PhyslibColdAtoms.Scattering.StripDesign.windowEstimate`

The same estimate at full coverage.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.windowEstimate {t : ℝ} (ht : t ∈ Set.Icc 1000 2000) :
  (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).Tuned
    (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).rapid
```

Definition:

```lean
def windowEstimate : Tuned (earlyAt t ht) (earlyAt t ht).rapid :=
  wideEstimate _ ht (by rw [early_share ht]; norm_num)
```

### `PhyslibColdAtoms.Scattering.StripDesign.earlyLaw`

Observed law at the given time, written with the same fixed selection
for every time in the interval.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.earlyLaw {t : ℝ} (ht : t ∈ Set.Icc 1000 2000)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def earlyLaw : BellLaw :=
  short.selection.mixedBellLaw (sphereMeasurement t g) ν
    (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    (hs.mono fun _ h => short.overlap h) ((earlyAt t ht).full_weight hg).1
```

### `PhyslibColdAtoms.Scattering.StripDesign.earlyLaw_eq`

The time-dependent phase half-width is only a different description
of the same laboratory window.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.earlyLaw_eq {t : ℝ} (ht : t ∈ Set.Icc 1000 2000)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (hs' :
    ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν,
      (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).Allowed s) :
  PhyslibColdAtoms.Scattering.StripDesign.earlyLaw ht ν p q hs hg =
    (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).presetLaw ν p q hs' hg
```

Hypotheses:

- `ht : t ∈ Set.Icc 1000 2000`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, PhyslibColdAtoms.Scattering.StripDesign.short.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hs' : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, (PhyslibColdAtoms.Scattering.StripDesign.earlyAt t ht).Allowed s`
