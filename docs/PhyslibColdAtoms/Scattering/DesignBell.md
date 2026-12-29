# From a strip design to a fixed-count Bell test

Module `PhyslibColdAtoms.Scattering.DesignBell`, source [`PhyslibColdAtoms/Scattering/DesignBell.lean`](../../../PhyslibColdAtoms/Scattering/DesignBell.lean).

## Overview

A single choice of flight time, width, count and phases applies to every
record. Average the jointly admitted fraction over the source. In the
Bell score and the test keep all pairs, including pairs accepted at one
station only and pairs missed at both stations. The phase and second
moment estimates can be made quadratic in the chosen width.

## Key results

* `StripDesign.joint_admission` guarantees a fraction passing both
  local filters, before detector loss.
* `StripDesign.bell` gives the corresponding excess on all pairs.
* `StripDesign.long_scores` gives the two score estimates together.
* `StripDesign.test` bounds each testing error by 5% for a count
  satisfying the explicit rate inequality.

## Hypotheses

One distinguishable pair of unit masses, unit hard sphere, ℏ = 1,
one common relative input within 10⁻⁹ of the correlated shell in L².
The setting-independent law of half total momentum is supported on
the design's allowed box. Time is at least 10⁸ and the nominal first-input
volume is at least 10⁻¹¹.
Use coherent local filters, fixed calibrated drives and phase errors
per arm, the full square-pulse ladders without further interaction or
spontaneous emission, and independent 85% detection. The test uses a
fixed count, independent identically distributed records and uniform
independent settings under both the local null and the stated alternative.

### `PhyslibColdAtoms.Scattering.StripDesign.jointFraction`

Probability that both local filters pass, before the detectors act.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.jointFraction (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def jointFraction (x : SquareIntegrable) : ℝ :=
  ∫ s, pairedWeight (D.selection.joint s) x / ‖x‖ ^ 2 ∂ν
```

### `PhyslibColdAtoms.Scattering.StripDesign.joint_of_budget`

Any common sector budget bounds joint admission after averaging.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.joint_of_budget
  (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {x : PhyslibColdAtoms.Scattering.SquareIntegrable}
  {f «δ» ρ : ℝ} (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.selection.Budget s x f «δ» ρ) :
  f ≤ D.jointFraction ν x
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.selection.Budget s x f «δ» ρ`

### `PhyslibColdAtoms.Scattering.StripDesign.joint_admission`

The floor on the probability of joint admission survives averaging
over the unobserved total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.joint_admission
  (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (he : D.Eligible) (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  D.admission ≤ D.jointFraction ν (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `he : D.Eligible`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.scanLaw`

The mixed law on all nine outcomes at the four fixed phase pairs.
Only the phase is scanned on each calibrated arm.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.scanLaw (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (he : D.Eligible)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def scanLaw : BellLaw :=
  D.selection.mixedBellLaw (sphereMeasurement D.time g) ν
    (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
    (hs.mono fun _ h => D.overlap h) (D.budget he D.allowed_zero hg).positive
```

### `PhyslibColdAtoms.Scattering.StripDesign.scanLaw_chsh`

The observed CHSH score is the signed sum of the four correlations
of the mixed readout, with no conditioning on detection.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.scanLaw_chsh (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (he : D.Eligible)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  (D.scanLaw ν p q he hs hg).chsh =
    D.selection.mixedCHSH (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ν (p.scan 0)
      (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4)) (q.scan (5 * Real.pi / 4))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `he : D.Eligible`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.bell`

The all-pair guarantee for any eligible design and source law.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.bell (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (he : D.Eligible)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  2 + D.excess ≤ (D.scanLaw ν p q he hs hg).chsh
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `he : D.Eligible`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.long_scores`

The common seen fraction controls both the excess and the fourth
correlation in the long-flight estimate.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.long_scores (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (he : D.Eligible)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have Q := D.scanLaw ν p q he hs hg;
  have u := D.selection.fraction (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ν;
  D.admission ≤ u ∧
    2 + PhyslibColdAtoms.Scattering.StripDesign.margin D.width * u ≤ Q.chsh ∧
      1 -
          4 *
              (PhyslibColdAtoms.Scattering.StripDesign.moment D.width +
                PhyslibColdAtoms.Scattering.StripDesign.margin D.width / 8) *
            u ≤
        PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `he : D.Eligible`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.test`

The product test has false-alarm and miss probability at most
1/20 each. The count, bet and design are fixed before collecting data.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.test (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (he : D.Eligible)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} (hn : 1536 ≤ ↑n * D.rate) :
  L.ControlsErrors (D.scanLaw ν p q he hs hg)
    (PhyslibColdAtoms.Scattering.BellLaw.productReject D.bet n)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `he : D.Eligible`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : 1536 ≤ ↑n * D.rate`
