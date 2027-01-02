# One phase shift for the whole source

Module `PhyslibColdAtoms.Scattering.ObservedFringe`, source [`PhyslibColdAtoms/Scattering/ObservedFringe.lean`](../../../PhyslibColdAtoms/Scattering/ObservedFringe.lean).

## Overview

Average the detector tables at fixed settings, across all incident
pairs and all total momenta. The resulting correlation has just one
complex coefficient. It is the average of the sector coefficients,
whose phases may cancel. A single common shift at Bob's station
attains the largest signed CHSH value even when the coefficient vanishes.

## Key results

* `KickSelection.observed_eq` and `KickSelection.observed_recover`
  give the fringe and recover its coefficients from three correlations.
* `KickSelection.observed_fixed` gives the score for the original four
  phases without any adjustment. `KickSelection.observed_preset_recover`
  uses three of those same four correlations.
* `KickSelection.observed_le` bounds every four-phase choice.
  `KickSelection.observed_max` and `KickSelection.observed_violation_iff`
  give the attainable maximum and its exact violation criterion.

## Hypotheses

A setting-independent classical distribution of half total momenta,
common relative packet of positive weight, fixed local filters with
the stated overlap geometry, fixed drive and calibration offset on
each arm and independent 85% detection. Phase selection is common to
the entire source. The three correlations are population values.

### `PhyslibColdAtoms.Scattering.KickSelection.observed`

Correlation on all nine observed cells at each pair of scan angles.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.observed (S : PhyslibColdAtoms.Scattering.KickSelection)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3) (a b : ℝ) : ℝ
```

Definition:

```lean
def observed (a b : ℝ) : ℝ :=
  clickProduct (S.mixedTable x (p.scan a) (q.scan b) ν)
```

### `PhyslibColdAtoms.Scattering.KickSelection.observedBackground`

Mean constant term, including unpaired admissions and all rejections.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.observedBackground
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def observedBackground : ℝ := ∫ s, S.sectorBackground s p q x ∂ν
```

### `PhyslibColdAtoms.Scattering.KickSelection.observedCoefficient`

Average the complex amplitudes of the fringes, preserving their signs and phases.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.observedCoefficient
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
def observedCoefficient : ℂ := ∫ s, S.sectorCoefficient s p q x ∂ν
```

### `PhyslibColdAtoms.Scattering.KickSelection.observed_zero`

Concentration at total momentum zero gives the stationary table at every phase.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_zero
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a b : ℝ) :
  S.observed p q x (MeasureTheory.Measure.dirac 0) a b =
    PhyslibColdAtoms.Scattering.clickProduct (S.table (p.scan a) (q.scan b) x)
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_sector_coefficients`

Both integrals exist under the same hypotheses as the observed detector law.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_sector_coefficients
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  MeasureTheory.Integrable (fun s => S.sectorBackground s p q x) ν ∧
    MeasureTheory.Integrable (fun s => S.sectorCoefficient s p q x) ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_eq`

Source averaging precedes any adjustment of the settings.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_eq
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  S.observed p q x ν =
    PhyslibQuantumMechanics.Bell.fringe (S.observedBackground p q x ν)
      (S.observedCoefficient p q x ν)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_recover`

Population correlations at three phase pairs determine all the coefficients.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_recover
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  have C := S.observed p q x ν;
  have B := S.observedBackground p q x ν;
  have K := S.observedCoefficient p q x ν;
  (C 0 0 + C 0 Real.pi) / 2 = B ∧ (C 0 0 - C 0 Real.pi) / 2 = K.re ∧ C 0 (Real.pi / 2) - B = K.im
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_preset_recover`

The original settings already determine the whole fringe. Their
middle two correlations coincide. The three distinct phase sums give
the mean and both quadratures. These are population identities,
with no inference from estimated means.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_preset_recover
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  have C := S.observed p q x ν;
  have B := S.observedBackground p q x ν;
  have K := S.observedCoefficient p q x ν;
  have c₀₀ := C 0 (3 * Real.pi / 4);
  have c₀₁ := C 0 (5 * Real.pi / 4);
  have c₁₀ := C (Real.pi / 2) (3 * Real.pi / 4);
  have c₁₁ := C (Real.pi / 2) (5 * Real.pi / 4);
  c₀₁ = c₁₀ ∧ (c₀₀ + c₁₁) / 2 = B ∧ c₁₁ - c₀₁ = √2 * K.re ∧ c₀₀ - c₀₁ = √2 * K.im
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_fixed`

The original signed test at phases 0, π/2 and 3π/4, 5π/4 needs
only the real part of the observed coefficient.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_fixed
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  S.mixedCHSH x ν (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4)) =
    2 * S.observedBackground p q x ν - 2 * √2 * (S.observedCoefficient p q x ν).re
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_le`

No choice of the four phases exceeds the optimum for the averaged coefficient.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_le
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
  (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS (S.observed p q x ν) a₀ a₁ b₀ b₁ ≤
    2 * S.observedBackground p q x ν + 2 * √2 * ‖S.observedCoefficient p q x ν‖
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_max`

With the two settings on each arm in quadrature, shifting Bob's
pair together attains the maximum, including at zero visibility.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_max
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) (a b : ℝ) :
  IsGreatest
    (Set.range fun h =>
      PhyslibQuantumMechanics.Bell.bellS (S.observed p q x ν) a (a + Real.pi / 2) (b + h)
        (b + h + Real.pi / 2))
    (2 * S.observedBackground p q x ν + 2 * √2 * ‖S.observedCoefficient p q x ν‖)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_shift`

The phase adjustment is chosen from the integrated coefficient and
the reference phases alone. No event-by-event information is needed.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_shift
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) (a b : ℝ) :
  have h := PhyslibQuantumMechanics.Bell.fringeShift (S.observedCoefficient p q x ν) a b;
  PhyslibQuantumMechanics.Bell.bellS (S.observed p q x ν) a (a + Real.pi / 2) (b + h)
      (b + h + Real.pi / 2) =
    2 * S.observedBackground p q x ν + 2 * √2 * ‖S.observedCoefficient p q x ν‖
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.observed_violation_iff`

Exact criterion for a signed violation with one common phase adjustment.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.observed_violation_iff
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) (a b : ℝ) :
  (∃ h,
      2 <
        PhyslibQuantumMechanics.Bell.bellS (S.observed p q x ν) a (a + Real.pi / 2) (b + h)
          (b + h + Real.pi / 2)) ↔
    1 < S.observedBackground p q x ν + √2 * ‖S.observedCoefficient p q x ν‖
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`
