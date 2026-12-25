# The momentum amplitudes of the colliding packet

Module `PhyslibColdAtoms.Scattering.MeasuredMomenta`, source [`PhyslibColdAtoms/Scattering/MeasuredMomenta.lean`](../../../PhyslibColdAtoms/Scattering/MeasuredMomenta.lean).

## Overview

The momentum amplitudes of a wave are its Fourier transform. For the exact packet of two atoms they are
`momenta`. Without the phases `e^{-ic|K|²t}` of the free flight they settle long after the
collision, in the mean square, to `outMomenta`: the beam plus the scattered atoms with the amplitude `f`.

## Key results

* `momenta` : the momentum amplitudes of a square integrable wave; `momenta_freePacket` : those of a
  free packet are `φ(K) e^{-ic|K|²t}`; `integral_norm_sq_momenta` : Plancherel's theorem.
* `LongTail.tendsto_momenta` : **the momenta of the atoms after the collision**.

## Hypotheses

Those of `PacketParts`.

## A. The Fourier transform that goes back

### `PhyslibColdAtoms.Scattering.fourierInv_toLp_ae`

For a function that is integrable and square integrable, the inverse Fourier transform on `L²` is the
Fourier integral at the opposite point.

```lean
theorem PhyslibColdAtoms.Scattering.fourierInv_toLp_ae {f : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h1 : MeasureTheory.Integrable f MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  ↑↑(FourierTransformInv.fourierInv (MeasureTheory.MemLp.toLp f h2)) =ᵐ[MeasureTheory.volume]
    fun x => FourierTransform.fourier f (-x)
```

Hypotheses:

- `h1 : MeasureTheory.Integrable f MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume`

## B. The momentum amplitudes of a wave

### `PhyslibColdAtoms.Scattering.momenta`

**The momentum amplitudes** `(2π)⁻³ ∫ Ψ(x) e^{-i⟨K, x⟩} dx` of a wave, with the Fourier transform on `L²`.
Zero for a wave that is not square integrable.

```lean
def PhyslibColdAtoms.Scattering.momenta (Ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def momenta (Ψ : Space3 → ℂ) (K : Space3) : ℂ := by
  classical
  exact if h : MemLp Ψ 2 then
    (((2 * Real.pi) ^ 3)⁻¹ : ℝ) * (𝓕 (h.toLp Ψ) : Lp ℂ 2 (volume : Measure Space3)) ((2 * Real.pi)⁻¹ • K) else 0
```

### `PhyslibColdAtoms.Scattering.momenta_eq`

```lean
theorem PhyslibColdAtoms.Scattering.momenta_eq {Ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume) (K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.momenta Ψ K =
    ↑((2 * Real.pi) ^ 3)⁻¹ *
      ↑↑(FourierTransform.fourier (MeasureTheory.MemLp.toLp Ψ h)) ((2 * Real.pi)⁻¹ • K)
```

Hypotheses:

- `h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.memLp_momenta`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_momenta {Ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.momenta Ψ) 2 MeasureTheory.volume
```

Hypotheses:

- `h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.integral_norm_sq_momenta`

**Plancherel's theorem**: `(2π)³ ∫ |momenta|² = ∫ |Ψ|²`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_norm_sq_momenta {Ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume) :
  (2 * Real.pi) ^ 3 *
      ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖PhyslibColdAtoms.Scattering.momenta Ψ K‖ ^ 2 =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖Ψ x‖ ^ 2
```

Hypotheses:

- `h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.momenta_sub`

```lean
theorem PhyslibColdAtoms.Scattering.momenta_sub {Ψ Φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume)
  (g : MeasureTheory.MemLp Φ 2 MeasureTheory.volume) :
  ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
    PhyslibColdAtoms.Scattering.momenta (fun x => Ψ x - Φ x) K =
      PhyslibColdAtoms.Scattering.momenta Ψ K - PhyslibColdAtoms.Scattering.momenta Φ K
```

Hypotheses:

- `h : MeasureTheory.MemLp Ψ 2 MeasureTheory.volume`
- `g : MeasureTheory.MemLp Φ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.momenta_freePacket`

**The momentum amplitudes of a free packet** are the ones it is made of, with the phases of the flight.

```lean
theorem PhyslibColdAtoms.Scattering.momenta_freePacket {k₁ k₂ c : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) :
  ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
    PhyslibColdAtoms.Scattering.momenta (PhyslibColdAtoms.Scattering.freePacket φ c t) K =
      PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * φ K
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

## C. The momenta after the collision

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta`

**The momenta of the atoms after the collision**: without the phase of the flight the momentum
amplitudes of the exact packet settle to `outMomenta`, the beam and the scattered atoms with the
amplitude `f`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (K : PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.momenta (L.wholePacket φ c t) K -
              PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * L.outMomenta φ K‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
