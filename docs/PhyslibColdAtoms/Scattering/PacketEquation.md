# The colliding wave packet solves the equation of motion

Module `PhyslibColdAtoms.Scattering.PacketEquation`, source [`PhyslibColdAtoms/Scattering/PacketEquation.lean`](../../../PhyslibColdAtoms/Scattering/PacketEquation.lean).

## Overview

The packet of exact scattering waves solves the time-dependent equation of the relative motion,
`iħ ∂Ψ/∂t = (ħ²/2m_r)(-Δ + U)Ψ`, and vanishes at the core as the waves do. The equation is meant on
average over smooth functions `ζ`, because the potential may jump.

## Key results

* `LongTail.packet_equation` : **the equation of motion**.
* `LongTail.packet_core_uniform`, `LongTail.packet_core` : `|x| Ψ → 0` at the core, at all times at once.

## Hypotheses

Those of `PacketParts`. `OnlySolution` shows that there is no other solution with the same start.

### `PhyslibColdAtoms.Scattering.LongTail.exists_wave_bound`

The exact waves of a range have one bound away from the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_wave_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {a : ℝ} (ha : L.core < a) :
  ∃ B,
    0 ≤ B ∧
      ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂,
        ∀ (x : PhyslibColdAtoms.Scattering.Space3), a ≤ ‖x‖ → ‖L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x‖ ≤ B
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `ha : L.core < a`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_waveInSpace_vector`

The exact waves at a place depend continuously on the wave vector.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_waveInSpace_vector
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : L.core < ‖x‖) :
  ContinuousOn (fun K => L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x) (PhyslibColdAtoms.Scattering.shell k₁ k₂)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.packet_equation`

**The colliding packet solves the equation of motion** `iħ ∂Ψ/∂t = ħc(-Δ + U)Ψ` of the relative
motion, on average: for every smooth `ζ` that is zero except on a bounded region beyond the core,
`d/dt ∫ ζΨ = -ic ∫ (Uζ - Δζ)Ψ`. The potential may jump.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_equation {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hζ : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ) (t : ℝ) :
  HasDerivAt (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ζ x • L.packet φ c t x)
    (-(Complex.I * ↑c) *
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        (L.U ‖x‖ * ζ x - Laplacian.laplacian ζ x) • L.packet φ c t x)
    t
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hζ : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ`

### `PhyslibColdAtoms.Scattering.LongTail.packet_core_uniform`

The distance times the packet vanishes at the core, at all times at once.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_core_uniform {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (x : PhyslibColdAtoms.Scattering.Space3) in
    Filter.comap norm (nhdsWithin L.core (Set.Ioi L.core)),
    ∀ (c t : ℝ), ‖x‖ * ‖L.packet φ c t x‖ ≤ ε
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.LongTail.packet_core`

The distance times the packet vanishes at the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_core {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) :
  Filter.Tendsto (fun x => ‖x‖ * ‖L.packet φ c t x‖)
    (Filter.comap norm (nhdsWithin L.core (Set.Ioi L.core))) (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
