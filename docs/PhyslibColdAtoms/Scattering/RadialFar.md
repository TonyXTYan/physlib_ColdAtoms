# A packet of outgoing waves after a long flight

Module `PhyslibColdAtoms.Scattering.RadialFar`, source [`PhyslibColdAtoms/Scattering/RadialFar.lean`](../../../PhyslibColdAtoms/Scattering/RadialFar.lean).

## Overview

The packet `∫ e^{i(kr - ck²t)} A(k) dk` of `RadialPacket` is a free wave on a line. So after a long flight it
is found at `r = 2ckt` with the amplitude `A(k)`, up to a phase and a factor `t^{-1/2}`.

## Key results

* `lineFar` : the packet far away.
* `tendsto_lineFar` : `∫ |outPacket - lineFar|² dr → 0`; `lineFar_facts` : one bound for all times.

## Hypotheses

`A` is continuous on `[k₁, k₂]`, and `c > 0`.

### `PhyslibColdAtoms.Scattering.lineSpectrum`

The amplitudes with the spectrum in cycles, zero outside of the range.

```lean
def PhyslibColdAtoms.Scattering.lineSpectrum (k₁ k₂ : ℝ) (A : ℝ → ℂ) (w : ℝ) : ℂ
```

Definition:

```lean
noncomputable def lineSpectrum (k₁ k₂ : ℝ) (A : ℝ → ℂ) (w : ℝ) : ℂ := (Icc k₁ k₂).indicator A (2 * Real.pi * w)
```

### `PhyslibColdAtoms.Scattering.lineSpectrum_facts`

```lean
theorem PhyslibColdAtoms.Scattering.lineSpectrum_facts {k₁ k₂ : ℝ} {A : ℝ → ℂ}
  (hA : ContinuousOn A (Set.Icc k₁ k₂)) :
  MeasureTheory.Integrable (PhyslibColdAtoms.Scattering.lineSpectrum k₁ k₂ A) MeasureTheory.volume ∧
    MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.lineSpectrum k₁ k₂ A) 2 MeasureTheory.volume
```

Hypotheses:

- `hA : ContinuousOn A (Set.Icc k₁ k₂)`

### `PhyslibColdAtoms.Scattering.outPacket_eq_wave`

```lean
theorem PhyslibColdAtoms.Scattering.outPacket_eq_wave {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hk : k₁ ≤ k₂) (t r : ℝ) :
  PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r =
    ↑(2 * Real.pi) *
      PhyslibColdAtoms.TimeOfFlight.wave (2 * c) 1 0
        (PhyslibColdAtoms.Scattering.lineSpectrum k₁ k₂ A) r t
```

Hypotheses:

- `hk : k₁ ≤ k₂`

### `PhyslibColdAtoms.Scattering.lineFar`

The packet on a line after a long flight.

```lean
def PhyslibColdAtoms.Scattering.lineFar (c k₁ k₂ : ℝ) (A : ℝ → ℂ) (t r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def lineFar (c k₁ k₂ : ℝ) (A : ℝ → ℂ) (t r : ℝ) : ℂ :=
  (2 * Real.pi : ℝ) * farWave (2 * c) 1 (lineSpectrum k₁ k₂ A) r t
```

### `PhyslibColdAtoms.Scattering.tendsto_lineFar`

**The packet on a line after a long flight.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_lineFar {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hc : 0 < c) (hk : k₁ ≤ k₂)
  (hA : ContinuousOn A (Set.Icc k₁ k₂)) :
  Filter.Tendsto
    (fun t =>
      ∫ (r : ℝ),
        ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r -
              PhyslibColdAtoms.Scattering.lineFar c k₁ k₂ A t r‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hc : 0 < c`
- `hk : k₁ ≤ k₂`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`

### `PhyslibColdAtoms.Scattering.lineFar_facts`

One bound for all times.

```lean
theorem PhyslibColdAtoms.Scattering.lineFar_facts {c k₁ k₂ : ℝ} {A : ℝ → ℂ} (hc : 0 < c) (hk : k₁ ≤ k₂)
  (hA : ContinuousOn A (Set.Icc k₁ k₂)) {M : ℝ} (hM : ∀ k ∈ Set.Icc k₁ k₂, ‖A k‖ ≤ M) {t : ℝ}
  (ht : 0 < t) :
  MeasureTheory.Integrable
      (fun r =>
        ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r -
              PhyslibColdAtoms.Scattering.lineFar c k₁ k₂ A t r‖ ^
          2)
      MeasureTheory.volume ∧
    ∫ (r : ℝ),
        ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ A t r -
              PhyslibColdAtoms.Scattering.lineFar c k₁ k₂ A t r‖ ^
          2 ≤
      8 * Real.pi * (M ^ 2 * (k₂ - k₁))
```

Hypotheses:

- `hc : 0 < c`
- `hk : k₁ ≤ k₂`
- `hA : ContinuousOn A (Set.Icc k₁ k₂)`
- `hM : ∀ k ∈ Set.Icc k₁ k₂, ‖A k‖ ≤ M`
- `ht : 0 < t`
