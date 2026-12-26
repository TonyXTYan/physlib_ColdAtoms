# The slopes of a free packet

Module `PhyslibColdAtoms.Scattering.FreeSlopes`, source [`PhyslibColdAtoms/Scattering/FreeSlopes.lean`](../../../PhyslibColdAtoms/Scattering/FreeSlopes.lean).

## Overview

A free packet with the amplitude `θ` is smooth in space. Its slope along an axis is the free packet with the amplitude
`iK_j θ`, and `-ΔΨ` is the one with the amplitude `|K|²θ`. In time it changes at the rate `-ic` times the latter, in
the mean square.

## Key results

* `IsPacket.contDiff_freePacket` : a free packet is smooth.
* `IsPacket.fderiv_freePacket`, `IsPacket.laplacian_freePacket` : its slopes.
* `IsPacket.integral_sq_step_le` : **its change in time**, up to the square of the time step.

### `PhyslibColdAtoms.Scattering.slopeAmp`

The amplitude of the slope along an axis.

```lean
def PhyslibColdAtoms.Scattering.slopeAmp (i : Fin 3) (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def slopeAmp (i : Fin 3) (θ : Space3 → ℂ) (K : Space3) : ℂ := Complex.I * (K i : ℝ) * θ K
```

### `PhyslibColdAtoms.Scattering.energyAmp`

The amplitude times the energy `|K|²`.

```lean
def PhyslibColdAtoms.Scattering.energyAmp (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def energyAmp (θ : Space3 → ℂ) (K : Space3) : ℂ := (‖K‖ ^ 2 : ℝ) * θ K
```

### `PhyslibColdAtoms.Scattering.IsPacket.mul_left`

An amplitude times a continuous function.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.mul_left {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  {a : PhyslibColdAtoms.Scattering.Space3 → ℂ} (ha : Continuous a) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ fun K => a K * θ K
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `ha : Continuous a`

### `PhyslibColdAtoms.Scattering.IsPacket.slopeAmp`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.slopeAmp {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (i : Fin 3) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ (PhyslibColdAtoms.Scattering.slopeAmp i θ)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.energyAmp`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.energyAmp {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ (PhyslibColdAtoms.Scattering.energyAmp θ)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.freePacket_fourier`

The free packet as a Fourier transform.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.freePacket_fourier {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.freePacket θ c t x =
    FourierTransform.fourier (fun K => PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * θ K)
      (-(2 * Real.pi)⁻¹ • x)
```

### `PhyslibColdAtoms.Scattering.IsPacket.contDiff_freePacket`

**A free packet is smooth in space.**

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.contDiff_freePacket {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (c t : ℝ) : ContDiff ℝ (↑⊤) (PhyslibColdAtoms.Scattering.freePacket θ c t)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.fderiv_freePacket`

The slope along an axis.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.fderiv_freePacket {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (c t : ℝ) (i : Fin 3) (x : PhyslibColdAtoms.Scattering.Space3) :
  (fderiv ℝ (PhyslibColdAtoms.Scattering.freePacket θ c t) x) (PhyslibColdAtoms.Scattering.axis i) =
    PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.slopeAmp i θ) c t x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.laplacian_freePacket`

**The curvature of a free packet.**

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.laplacian_freePacket {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  Laplacian.laplacian (PhyslibColdAtoms.Scattering.freePacket θ c t) x =
    -PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.energyAmp θ) c t x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.stepAmp`

What a step in time adds beyond the slope.

```lean
def PhyslibColdAtoms.Scattering.stepAmp (c τ : ℝ) (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.stepAmp (c τ : ℝ) (θ : Space3 → ℂ) (K : Space3) : ℂ :=
  (energyPhase c τ ‖K‖ - 1 + Complex.I * (c * ‖K‖ ^ 2 * τ : ℝ)) * θ K
```

### `PhyslibColdAtoms.Scattering.IsPacket.stepAmp`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.stepAmp {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (c τ : ℝ) : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ (PhyslibColdAtoms.Scattering.stepAmp c τ θ)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.freePacket_step`

One step in time.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.freePacket_step {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (c s t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.freePacket θ c s x - PhyslibColdAtoms.Scattering.freePacket θ c t x -
      ↑(s - t) *
        (-(Complex.I * ↑c) *
          PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.energyAmp θ) c t x) =
    PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.stepAmp c (s - t) θ) c t x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.integral_sq_step_le`

**The change of a free packet in time**: what a step adds beyond the slope is of the second order.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.integral_sq_step_le {k₁ k₂ c : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hc : 0 < c) (s t : ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      ‖PhyslibColdAtoms.Scattering.freePacket (PhyslibColdAtoms.Scattering.stepAmp c (s - t) θ) c t
            x‖ ^
        2 ≤
    (PhyslibColdAtoms.Scattering.waveNorm * (c * k₂ ^ 2) ^ 2 *
          √(∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖θ K‖ ^ 2) *
        (s - t) ^ 2) ^
      2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hc : 0 < c`
