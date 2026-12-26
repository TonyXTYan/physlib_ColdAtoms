# A calibrated pulse over a continuum of momenta

Module `PhyslibColdAtoms.Scattering.KickReadout`, source [`PhyslibColdAtoms/Scattering/KickReadout.lean`](../../../PhyslibColdAtoms/Scattering/KickReadout.lean).

## Overview

The same square pulse acts on every ladder in the admitted region.
Its strength and phase are constant. The diagonal frequencies vary
with the input momentum. Convergence of finite ladder evolutions gives
measurable transition amplitudes for the infinite ladder.

## Key results

* `KickSetting.frequencies` relates both local ladders to the physical
  momenta at every rung.
* `integrable_kickCounts` justifies integrating each outcome of the
  detector law. A pointwise identity alone would not ensure this.
* `kickCounts_score` relates the detector counts to the local score.

## Hypotheses

Total momentum zero, equal masses one and ℏ = 1. The independent
lattice Hamiltonians apply once the collision measurement state has
been prepared. No further interaction between the atoms is included.
A pulse lasts 25π in ladder units or 1600π in the collision time units.

### `PhyslibColdAtoms.Scattering.KickSetting`

One pulse, fixed across the window, with intended phase `θ`.
The strength is expressed in the scaled ladder units.

```lean
structure PhyslibColdAtoms.Scattering.KickSetting (θ : ℝ) : Type
```

Definition:

```lean
structure KickSetting (θ : ℝ) where
  drive : ℝ
  phase : ℝ
  calibration : |drive - 1 / 50| + 1 / 50 * |phase - θ| ≤ 0.0001
```

### `PhyslibColdAtoms.Scattering.KickSetting.nominal`

Nominal settings meet the calibration requirements for every target phase.

```lean
def PhyslibColdAtoms.Scattering.KickSetting.nominal (θ : ℝ) : PhyslibColdAtoms.Scattering.KickSetting θ
```

Definition:

```lean
def nominal (θ : ℝ) : KickSetting θ := ⟨1/50, θ, by norm_num⟩
```

### `PhyslibColdAtoms.Scattering.KickSetting.offset`

Extend the frequency parameter by zero outside the admitted region.
Only its value inside the window contributes to the integrals.

```lean
def PhyslibColdAtoms.Scattering.KickSetting.offset (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def offset (k : Space3) : ℝ := kickWindow.indicator (fun k => -kickDetuning k / 4) k
```

### `PhyslibColdAtoms.Scattering.KickSetting.pulse`

Full ladder pulse for the two inputs labelled by `k`.

```lean
def PhyslibColdAtoms.Scattering.KickSetting.pulse {θ : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting θ) (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bragg.CertifiedPulse θ
```

Definition:

```lean
def pulse (a : KickSetting θ) (k : Space3) : CertifiedPulse θ :=
  CertifiedPulse.lattice (offset_bound k) a.calibration
```

### `PhyslibColdAtoms.Scattering.KickSetting.frequencies`

The two opposite kicks give identical shifted kinetic frequencies.
The factor 64 converts the physical frequencies to the units of the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSetting.frequencies {θ : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting θ) {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) (n : ℤ) :
  (a.pulse k).freq n =
      64 *
        (‖k + ↑n • PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
          (‖k‖ ^ 2 + ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4) ∧
    (a.pulse k).freq n =
      64 *
        (‖-k + ↑n • -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
          (‖-k‖ ^ 2 + ‖-k + -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4)
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`

### `PhyslibColdAtoms.Scattering.KickSetting.measurable_negative`

The amplitude at the negative port is measurable in the momentum label.

```lean
theorem PhyslibColdAtoms.Scattering.KickSetting.measurable_negative {θ : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting θ) (j : Fin 2) :
  Measurable fun k => (a.pulse k).negative j
```

### `PhyslibColdAtoms.Scattering.kickCounts`

Nine joint weights at a given momentum label, before integration.

```lean
def PhyslibColdAtoms.Scattering.kickCounts {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
def kickCounts (k : Space3) : Click → Click → ℝ :=
  kickClicks (a.pulse k) (b.pulse k) (x k) (x (k + kickQ))
```

### `PhyslibColdAtoms.Scattering.kickCounts_score`

The integrand of the measured correlation with all detector outcomes.

```lean
theorem PhyslibColdAtoms.Scattering.kickCounts_score {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.clickProduct (PhyslibColdAtoms.Scattering.kickCounts a b x k) =
    PhyslibColdAtoms.Scattering.ladderScore (a.pulse k) (b.pulse k) (↑↑x k)
      (↑↑x (k + PhyslibColdAtoms.Scattering.kickQ))
```

### `PhyslibColdAtoms.Scattering.integrable_kickCounts`

The incident weight dominates each cell, including the undetected outcomes.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_kickCounts {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (i j : PhyslibQuantumMechanics.Bell.Click) :
  MeasureTheory.Integrable (fun k => PhyslibColdAtoms.Scattering.kickCounts a b x k i j)
    MeasureTheory.volume
```
