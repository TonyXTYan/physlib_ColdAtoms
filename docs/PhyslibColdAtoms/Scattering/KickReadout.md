# A calibrated pulse over a continuum of momenta

Module `PhyslibColdAtoms.Scattering.KickReadout`, source [`PhyslibColdAtoms/Scattering/KickReadout.lean`](../../../PhyslibColdAtoms/Scattering/KickReadout.lean).

## Overview

The same square pulse acts on every ladder in the admitted region.
Its strength and phase are constant. The diagonal frequencies vary
with the input momentum. Convergence of finite ladder evolutions gives
measurable transition amplitudes for the infinite ladder.

## Key results

* `KickSelection.frequencies` relates both local ladders to the physical
  momenta at every rung.
* `KickSelection.integrable_counts` justifies integrating each outcome of the
  detector law. A pointwise identity alone would not ensure this.
* `KickSelection.counts_score` relates the detector counts to the local score.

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

### `PhyslibColdAtoms.Scattering.KickSelection`

A fixed selection of first inputs. The opposite station uses the
negative momenta. The translated partners are determined by the same kick.

```lean
structure PhyslibColdAtoms.Scattering.KickSelection : Type
```

Definition:

```lean
structure KickSelection where
  /-- First inputs of the paired ladders, chosen before the settings. -/
  labels : Set Space3
  /-- The selection admits probability integrals. -/
  measurable : MeasurableSet labels
  /-- The transverse ball ensures unique rung labels. -/
  subset : labels ⊆ transverseRegion
  /-- At every selected momentum the drive is within the certified detuning range. -/
  detuning : ∀ {k}, k ∈ labels → |kickDetuning k| ≤ 0.0001
```

### `PhyslibColdAtoms.Scattering.KickSelection.central`

The original single strip about equal kinetic energy.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.central : PhyslibColdAtoms.Scattering.KickSelection
```

Definition:

```lean
def central : KickSelection :=
  ⟨kickWindow, measurableSet_kickWindow, kickWindow_subset, fun hk => kickDetuning_le hk⟩
```

### `PhyslibColdAtoms.Scattering.KickSelection.offset`

Extend the frequency parameter by zero outside the admitted region.
Only its value inside the window contributes to the integrals.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.offset (S : PhyslibColdAtoms.Scattering.KickSelection)
  (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def offset (k : Space3) : ℝ := S.labels.indicator (fun k => -kickDetuning k / 4) k
```

### `PhyslibColdAtoms.Scattering.KickSelection.offset_of_mem`

The selected detuning depends on the momentum alone.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.offset_of_mem
  (S : PhyslibColdAtoms.Scattering.KickSelection) {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ S.labels) : S.offset k = -PhyslibColdAtoms.Scattering.kickDetuning k / 4
```

Hypotheses:

- `hk : k ∈ S.labels`

### `PhyslibColdAtoms.Scattering.KickSelection.pulse`

Full ladder pulse for the two inputs labelled by `k`.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.pulse (S : PhyslibColdAtoms.Scattering.KickSelection)
  {θ : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting θ) (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bragg.CertifiedPulse θ
```

Definition:

```lean
def pulse (a : KickSetting θ) (k : Space3) : CertifiedPulse θ :=
  CertifiedPulse.lattice (S.offset_bound k) a.calibration
```

### `PhyslibColdAtoms.Scattering.KickSelection.frequencies`

The two opposite kicks give identical shifted kinetic frequencies.
The factor 64 converts the physical frequencies to the units of the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.frequencies
  (S : PhyslibColdAtoms.Scattering.KickSelection) {θ : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting θ) {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ S.labels) (n : ℤ) :
  (S.pulse a k).freq n =
      64 *
        (‖k + ↑n • PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
          (‖k‖ ^ 2 + ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4) ∧
    (S.pulse a k).freq n =
      64 *
        (‖-k + ↑n • -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2 / 2 -
          (‖-k‖ ^ 2 + ‖-k + -PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) / 4)
```

Hypotheses:

- `hk : k ∈ S.labels`

### `PhyslibColdAtoms.Scattering.KickSelection.pulse_eq_of_mem`

Widening a filter leaves the entire pulse on a shared ladder unchanged.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.pulse_eq_of_mem
  (S : PhyslibColdAtoms.Scattering.KickSelection) {θ : ℝ}
  (T : PhyslibColdAtoms.Scattering.KickSelection) (a : PhyslibColdAtoms.Scattering.KickSetting θ)
  {k : PhyslibColdAtoms.Scattering.Space3} (hs : k ∈ S.labels) (ht : k ∈ T.labels) :
  S.pulse a k = T.pulse a k
```

Hypotheses:

- `hs : k ∈ S.labels`
- `ht : k ∈ T.labels`

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_negative`

The amplitude at the negative port is measurable in the momentum label.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_negative
  (S : PhyslibColdAtoms.Scattering.KickSelection) {θ : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting θ) (j : Fin 2) :
  Measurable fun k => (S.pulse a k).negative j
```

### `PhyslibColdAtoms.Scattering.KickSelection.counts`

Nine joint weights at a given momentum label, before integration.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.counts (S : PhyslibColdAtoms.Scattering.KickSelection)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
def counts (k : Space3) : Click → Click → ℝ :=
  kickClicks (S.pulse a k) (S.pulse b k) (x k) (x (k + kickQ))
```

### `PhyslibColdAtoms.Scattering.KickSelection.counts_score`

The integrand of the measured correlation with all detector outcomes.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.counts_score
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.clickProduct (S.counts a b x k) =
    PhyslibColdAtoms.Scattering.ladderScore (S.pulse a k) (S.pulse b k) (↑↑x k)
      (↑↑x (k + PhyslibColdAtoms.Scattering.kickQ))
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_ladder_counts`

Dependence on any measurable set of parameters, including both the
total and relative momenta of a pair.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_ladder_counts {α β : ℝ} {ι : Type}
  [MeasurableSpace ι] (p : ι → PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : ι → PhyslibQuantumMechanics.Bragg.CertifiedPulse β)
  (hp : ∀ (i : Fin 2), Measurable fun k => (p k).negative i)
  (hq : ∀ (i : Fin 2), Measurable fun k => (q k).negative i) {u w : ι → ℂ} (hu : Measurable u)
  (hw : Measurable w) (i j : PhyslibQuantumMechanics.Bell.Click) :
  Measurable fun k => PhyslibColdAtoms.Scattering.kickClicks (p k) (q k) (u k) (w k) i j
```

Hypotheses:

- `hp : ∀ (i : Fin 2), Measurable fun k => (p k).negative i`
- `hq : ∀ (i : Fin 2), Measurable fun k => (q k).negative i`
- `hu : Measurable u`
- `hw : Measurable w`

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_ladder_counts`

Measurable local transition amplitudes suffice for the nine integrals.
The two stations may experience different kinetic detunings.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_ladder_counts {α β : ℝ}
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (p : PhyslibColdAtoms.Scattering.Space3 → PhyslibQuantumMechanics.Bragg.CertifiedPulse α)
  (q : PhyslibColdAtoms.Scattering.Space3 → PhyslibQuantumMechanics.Bragg.CertifiedPulse β)
  (hp : ∀ (i : Fin 2), Measurable fun k => (p k).negative i)
  (hq : ∀ (i : Fin 2), Measurable fun k => (q k).negative i)
  (i j : PhyslibQuantumMechanics.Bell.Click) :
  MeasureTheory.Integrable
    (fun k =>
      PhyslibColdAtoms.Scattering.kickClicks (p k) (q k) (↑↑x k)
        (↑↑x (k + PhyslibColdAtoms.Scattering.kickQ)) i j)
    MeasureTheory.volume
```

Hypotheses:

- `hp : ∀ (i : Fin 2), Measurable fun k => (p k).negative i`
- `hq : ∀ (i : Fin 2), Measurable fun k => (q k).negative i`

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_counts`

The incident weight dominates each cell, including the undetected outcomes.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_counts
  (S : PhyslibColdAtoms.Scattering.KickSelection) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (i j : PhyslibQuantumMechanics.Bell.Click) :
  MeasureTheory.Integrable (fun k => S.counts a b x k i j) MeasureTheory.volume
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

The central window with its calibrated pulse.

```lean
def PhyslibColdAtoms.Scattering.KickSetting.pulse {θ : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting θ) (k : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bragg.CertifiedPulse θ
```

Definition:

```lean
def pulse (a : KickSetting θ) (k : Space3) : CertifiedPulse θ :=
  KickSelection.central.pulse a k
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

Measurability for the central window.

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
