# Collisions of every square-integrable packet

Module `PhyslibColdAtoms.Scattering.AllPackets`, source [`PhyslibColdAtoms/Scattering/AllPackets.lean`](../../../PhyslibColdAtoms/Scattering/AllPackets.lean).

## Overview

What is proved for packets on a range of energies continues to every square-integrable amplitude `φ`, a Gaussian
among them. The colliding packet `flight` is then the limit, in the mean square, of packets of exact waves.

## Key results

* `freeFlight` : the free packet with the amplitudes `φ`.
* `LongTail.scatteringOperator` : **the scattering operator is unitary** on all square-integrable amplitudes.
* `LongTail.scatteringOperator_continuous` : for every continuous amplitude it is
  `φ_out(K) = φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.
* `LongTail.flight`, `LongTail.norm_flight` : the colliding packet, with the same number of atoms at every time.
* `LongTail.tendsto_flight_before`, `LongTail.tendsto_flight_after` : **it is the free packet long before, and
  the free packet with the scattered amplitudes long after**.
* `LongTail.flight_equation`, `LongTail.flight_core` : it solves the equation of motion and is zero in the core.

## Hypotheses

A core with the wave zero on it, a bounded potential, and `|U| ≤ D/r⁶` from some distance on. The colliding
packet is a square-integrable function at each time, so its values are fixed only up to a set of volume zero;
that it is continuous in space is not shown.

### `PhyslibColdAtoms.Scattering.waveNorm`

The factor between the norm of the amplitudes and that of the wave in space, `(2π)^{3/2}`.

```lean
def PhyslibColdAtoms.Scattering.waveNorm : ℝ
```

Definition:

```lean
noncomputable def waveNorm : ℝ := Real.sqrt ((2 * Real.pi) ^ 3)
```

### `PhyslibColdAtoms.Scattering.waveNorm_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.waveNorm_nonneg : 0 ≤ PhyslibColdAtoms.Scattering.waveNorm
```

### `PhyslibColdAtoms.Scattering.waveNorm_sq`

```lean
theorem PhyslibColdAtoms.Scattering.waveNorm_sq :
  PhyslibColdAtoms.Scattering.waveNorm ^ 2 = (2 * Real.pi) ^ 3
```

### `PhyslibColdAtoms.Scattering.tendsto_toLp_sub`

Two square-integrable functions are as far apart as the integral of the squared difference says.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_toLp_sub.{u_1} {ι : Type u_1} {l : Filter ι}
  {f g : ι → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hf : ∀ (i : ι), MeasureTheory.MemLp (f i) 2 MeasureTheory.volume)
  (hg : ∀ (i : ι), MeasureTheory.MemLp (g i) 2 MeasureTheory.volume)
  (h :
    Filter.Tendsto (fun i => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖f i x - g i x‖ ^ 2) l
      (nhds 0)) :
  Filter.Tendsto (fun i => MeasureTheory.MemLp.toLp (f i) ⋯ - MeasureTheory.MemLp.toLp (g i) ⋯) l
    (nhds 0)
```

Hypotheses:

- `hf : ∀ (i : ι), MeasureTheory.MemLp (f i) 2 MeasureTheory.volume`
- `hg : ∀ (i : ι), MeasureTheory.MemLp (g i) 2 MeasureTheory.volume`
- `h : Filter.Tendsto (fun i => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖f i x - g i x‖ ^ 2) l (nhds 0)`

## A. The free packet

### `PhyslibColdAtoms.Scattering.isPacketMap_freePacket`

The free packets as a map of the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.isPacketMap_freePacket (c t : ℝ) :
  PhyslibColdAtoms.Scattering.IsPacketMap PhyslibColdAtoms.Scattering.waveNorm fun φ =>
    PhyslibColdAtoms.Scattering.freePacket φ c t
```

### `PhyslibColdAtoms.Scattering.freeFlight`

**The free packet** with any square-integrable amplitudes, at the time `t`.

```lean
def PhyslibColdAtoms.Scattering.freeFlight (c t : ℝ) :
  PhyslibColdAtoms.Scattering.SquareIntegrable →L[ℂ] PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def freeFlight (c t : ℝ) : SquareIntegrable →L[ℂ] SquareIntegrable := (isPacketMap_freePacket c t).extend
```

### `PhyslibColdAtoms.Scattering.norm_freeFlight`

```lean
theorem PhyslibColdAtoms.Scattering.norm_freeFlight (c t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖(PhyslibColdAtoms.Scattering.freeFlight c t) f‖ = PhyslibColdAtoms.Scattering.waveNorm * ‖f‖
```

## B. The scattering operator

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_add`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_add {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : Continuous φ) (h' : Continuous χ) (K : PhyslibColdAtoms.Scattering.Space3) :
  L.scatteredMomenta (fun K => φ K + χ K) K = L.scatteredMomenta φ K + L.scatteredMomenta χ K
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : Continuous φ`
- `h' : Continuous χ`

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_const_mul`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_const_mul
  {L : PhyslibColdAtoms.Scattering.LongTail} (a : ℂ) (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (K : PhyslibColdAtoms.Scattering.Space3) :
  L.scatteredMomenta (fun K => a * φ K) K = a * L.scatteredMomenta φ K
```

### `PhyslibColdAtoms.Scattering.LongTail.isPacketMap_outMomenta`

The collision as a map of the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isPacketMap_outMomenta
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) :
  PhyslibColdAtoms.Scattering.IsPacketMap 1 L.outMomenta
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.scatteringOperator`

**The scattering operator**: it turns the momentum amplitudes before a collision into those after it, for
every square-integrable amplitude. It is linear, keeps the norm and reaches every amplitude, so it is unitary.

```lean
def PhyslibColdAtoms.Scattering.LongTail.scatteringOperator {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) :
  PhyslibColdAtoms.Scattering.SquareIntegrable ≃ₗᵢ[ℂ] PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def scatteringOperator : SquareIntegrable ≃ₗᵢ[ℂ] SquareIntegrable :=
  LinearIsometryEquiv.ofSurjective (scatteringIsometry hR hD) (surjective_scatteringIsometry hR hD)
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteringOperator_toLp`

On a packet it is the formula with the amplitude `f`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteringOperator_toLp
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (MeasureTheory.MemLp.toLp φ ⋯) =
    MeasureTheory.MemLp.toLp (L.outMomenta φ) ⋯
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.scatteringOperator_symm_toLp`

On a packet its inverse is the formula with `f*`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteringOperator_symm_toLp
  {L : PhyslibColdAtoms.Scattering.LongTail} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD).symm
      (MeasureTheory.MemLp.toLp θ ⋯) =
    MeasureTheory.MemLp.toLp (L.inMomenta θ) ⋯
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta_cutPacket`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outMomenta_cutPacket {L : PhyslibColdAtoms.Scattering.LongTail}
  (n : ℕ) (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (K : PhyslibColdAtoms.Scattering.Space3) :
  L.outMomenta (PhyslibColdAtoms.Scattering.cutPacket n θ) K =
    ↑(PhyslibColdAtoms.Scattering.cutRange n ‖K‖) * L.outMomenta θ K
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteringOperator_continuous`

**The same formula holds for every continuous square-integrable amplitude**, a Gaussian among them:
`φ_out(K) = φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteringOperator_continuous
  {L : PhyslibColdAtoms.Scattering.LongTail} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hθ : Continuous θ)
  (h2 : MeasureTheory.MemLp θ 2 MeasureTheory.volume) :
  ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
          (MeasureTheory.MemLp.toLp θ h2)) =ᵐ[MeasureTheory.volume]
    L.outMomenta θ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hθ : Continuous θ`
- `h2 : MeasureTheory.MemLp θ 2 MeasureTheory.volume`

## C. The colliding packet

### `PhyslibColdAtoms.Scattering.LongTail.isPacketMap_wholePacket`

The packets of exact waves as a map of the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isPacketMap_wholePacket
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ) :
  PhyslibColdAtoms.Scattering.IsPacketMap PhyslibColdAtoms.Scattering.waveNorm fun φ =>
    L.wholePacket φ c t
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.flight`

**The colliding packet** with any square-integrable amplitudes, at the time `t`: the limit, in the mean
square, of packets of exact waves.

```lean
def PhyslibColdAtoms.Scattering.LongTail.flight {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ) :
  PhyslibColdAtoms.Scattering.SquareIntegrable →L[ℂ] PhyslibColdAtoms.Scattering.SquareIntegrable
```

Definition:

```lean
noncomputable def flight (hc : 0 < c) (t : ℝ) : SquareIntegrable →L[ℂ] SquareIntegrable :=
  (isPacketMap_wholePacket hR hD hc t).extend
```

### `PhyslibColdAtoms.Scattering.LongTail.flight_toLp`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_toLp {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  (PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) (MeasureTheory.MemLp.toLp φ ⋯) =
    MeasureTheory.MemLp.toLp (L.wholePacket φ c t) ⋯
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.norm_flight`

**It holds the same number of atoms at every time.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_flight {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ‖(PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f‖ =
    PhyslibColdAtoms.Scattering.waveNorm * ‖f‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.packet_in`

Long before the collision, in all of space.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_in {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖L.wholePacket φ c t x - PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2)
    Filter.atBot (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_flight_before`

**Long before the collision it is the free packet**, for every square-integrable amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_flight_before
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  Filter.Tendsto
    (fun t =>
      ‖(PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f -
          (PhyslibColdAtoms.Scattering.freeFlight c t) f‖)
    Filter.atBot (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_flight_after`

**Long after the collision it is the free packet with the scattered amplitudes**, for every
square-integrable amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_flight_after {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  Filter.Tendsto
    (fun t =>
      ‖(PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f -
          (PhyslibColdAtoms.Scattering.freeFlight c t)
            ((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.flight_core`

**It is zero in the core.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_core {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (t : ℝ)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3),
    ‖x‖ ≤ L.core → ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f) x = 0
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

## D. The equation of motion

### `PhyslibColdAtoms.Scattering.LongTail.flight_equation`

**It solves the equation of motion** `i ∂Ψ/∂t = c (-Δ + U) Ψ` on average over smooth functions `ζ`, for
every square-integrable amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_equation {L : PhyslibColdAtoms.Scattering.LongTail}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hζ : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ) (t : ℝ) :
  HasDerivAt
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        ζ x • ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f) x)
    (-(Complex.I * ↑c) *
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        (L.U ‖x‖ * ζ x - Laplacian.laplacian ζ x) •
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f) x)
    t
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hζ : PhyslibColdAtoms.Scattering.IsTestInSpace L.core ζ`
