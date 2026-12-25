# The momenta of two atoms after a collision

Module `PhyslibColdAtoms.Scattering.OutMomenta`, source [`PhyslibColdAtoms/Scattering/OutMomenta.lean`](../../../PhyslibColdAtoms/Scattering/OutMomenta.lean).

## Overview

Long after the collision the packet is again a free one, with new momentum amplitudes: those of the beam
plus those of the scattered atoms,
`φ_out(K) = φ(K) + (i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.
This is the scattering operator, computed from the stationary amplitude `f` with all partial waves. It
holds in every direction, also in those of the beam, where the two parts interfere.

## Key results

* `LongTail.scatteredMomenta`, `LongTail.outMomenta` : the amplitudes after the collision;
  `LongTail.isPacket_outMomenta` : they are a packet with the same energies.
* `LongTail.tendsto_scattered_free` : the packet of outgoing waves becomes a free packet.
* `LongTail.packet_out` : **after the collision the exact packet is the free one with the amplitudes
  `φ_out`**, `∫ |Ψ - Ψ_free[φ_out]|² → 0` beyond the core.

* `LongTail.packet_in_every_cone` : **where the atoms are found, in any direction**, the beam included.

## Hypotheses

Those of `PacketParts`. The packet is zero in the core (`LongTail.wholePacket`).

## A. The amplitudes after the collision

### `PhyslibColdAtoms.Scattering.IsPacket.mono`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.mono {k₁ k₂ k₁' k₂' : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (h0 : 0 < k₁') (h1 : k₁' ≤ k₁) (h2 : k₂ ≤ k₂') : PhyslibColdAtoms.Scattering.IsPacket k₁' k₂' φ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `h0 : 0 < k₁'`
- `h1 : k₁' ≤ k₁`
- `h2 : k₂ ≤ k₂'`

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta`

**The momentum amplitudes of the scattered atoms**:
`(i|K|/2π) ∫ φ(|K|e) f(|K|, e → K/|K|) dΩ(e)`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def scatteredMomenta (L : LongTail) (φ : Space3 → ℂ) (K : Space3) : ℂ :=
  Complex.I * ‖K‖ / (2 * Real.pi) *
    ∫ e : Direction, φ (‖K‖ • (e : Space3)) * L.ampAt ‖K‖ e K ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta`

**The momentum amplitudes after the collision**: the beam and the scattered atoms.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outMomenta (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def outMomenta (L : LongTail) (φ : Space3 → ℂ) (K : Space3) : ℂ :=
  φ K + L.scatteredMomenta φ K
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_smul`

On the sphere `|K| = k` they are the amplitude `f`, summed over the directions of the beam.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_smul
  {L : PhyslibColdAtoms.Scattering.LongTail} (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) {k : ℝ} (hk : 0 < k) :
  L.scatteredMomenta φ (k • ↑n) =
    Complex.I * ↑k / (2 * ↑Real.pi) *
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        φ (k • ↑e) * L.fullAmplitude k (↑e) n ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_ray`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_ray {L : PhyslibColdAtoms.Scattering.LongTail}
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (n : ↑PhyslibColdAtoms.Scattering.Direction) {k : ℝ}
  (hk : 0 < k) :
  L.scatteredMomenta φ (k • ↑n) = Complex.I / (2 * ↑Real.pi * ↑k) * L.haloAmplitude φ n k
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_eq_zero
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {k₁ k₂ : ℝ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {K : PhyslibColdAtoms.Scattering.Space3} (hK : K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂) :
  L.scatteredMomenta φ K = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hK : K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.isPacket_scatteredMomenta`

The scattered atoms are a packet with the energies of the beam.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isPacket_scatteredMomenta
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ (L.scatteredMomenta φ)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.isPacket_outMomenta`

**The atoms after the collision are a packet with the energies of the beam.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isPacket_outMomenta {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ (L.outMomenta φ)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

## B. The outgoing waves become a free packet

### `PhyslibColdAtoms.Scattering.LongTail.farPacket`

The free packet after a long flight.

```lean
def PhyslibColdAtoms.Scattering.LongTail.farPacket (c : ℝ) (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def farPacket (c : ℝ) (θ : Space3 → ℂ) (t : ℝ) (x : Space3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℝ) * farWave (2 * c) 1 (fun w => θ ((2 * Real.pi) • w)) x t
```

### `PhyslibColdAtoms.Scattering.LongTail.aestronglyMeasurable_scatteredPacket`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.aestronglyMeasurable_scatteredPacket
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (t : ℝ) :
  MeasureTheory.AEStronglyMeasurable (L.scatteredPacket φ c t) MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.spectrum_facts`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.spectrum_facts {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {k₁ k₂ : ℝ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  MeasureTheory.Integrable (fun w => φ ((2 * Real.pi) • w)) MeasureTheory.volume ∧
    MeasureTheory.MemLp (fun w => φ ((2 * Real.pi) • w)) 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_farPacket`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_farPacket {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c k₁ k₂ : ℝ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c) {t : ℝ}
  (ht : 0 < t) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.LongTail.farPacket c φ t) 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_freePacket`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_freePacket {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c k₁ k₂ : ℝ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (t : ℝ) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.freePacket φ c t) 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_farPacket`

A free packet after a long flight.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_farPacket {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c k₁ k₂ : ℝ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.freePacket φ c t x -
              PhyslibColdAtoms.Scattering.LongTail.farPacket c φ t x‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_scatteredPacket`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_scatteredPacket
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
  MeasureTheory.MemLp (L.scatteredPacket φ c t) 2 MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_scattered_free`

**The packet of outgoing waves becomes a free packet** with the amplitudes `scatteredMomenta`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_scattered_free
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖L.scatteredPacket φ c t x -
              PhyslibColdAtoms.Scattering.freePacket (L.scatteredMomenta φ) c t x‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

## C. The exact packet after the collision

### `PhyslibColdAtoms.Scattering.LongTail.wholePacket`

The exact packet in all of space, with nothing in the core.

```lean
def PhyslibColdAtoms.Scattering.LongTail.wholePacket (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ) : PhyslibColdAtoms.Scattering.Space3 → ℂ
```

Definition:

```lean
noncomputable def wholePacket (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ) : Space3 → ℂ :=
  {x : Space3 | L.core < ‖x‖}.indicator (L.packet φ c t)
```

### `PhyslibColdAtoms.Scattering.LongTail.freePacket_outMomenta`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.freePacket_outMomenta
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c k₁ k₂ : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ) (t : ℝ)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.freePacket (fun K => φ K + χ K) c t x =
    PhyslibColdAtoms.Scattering.freePacket φ c t x + PhyslibColdAtoms.Scattering.freePacket χ c t x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_freePacket_core`

A free packet is outside the core long before and long after.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_freePacket_core
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c k₁ k₂ : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {T : Filter ℝ} [T.IsCountablyGenerated]
  (hT : T ≤ Filter.cocompact ℝ) (hc : c ≠ 0) (a : ℝ) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | a < ‖x‖}ᶜ,
        ‖PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2)
    T (nhds 0)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `[T.IsCountablyGenerated]`
- `hT : T ≤ Filter.cocompact ℝ`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.measurableSet_beyond`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measurableSet_beyond (a : ℝ) : MeasurableSet {x | a < ‖x‖}
```

### `PhyslibColdAtoms.Scattering.LongTail.memLp_wholePacket`

The exact packet is square integrable at every time.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_wholePacket {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) : MeasureTheory.MemLp (L.wholePacket φ c t) 2 MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.packet_out`

**After the collision the exact packet is the free one with the momentum amplitudes `outMomenta`**, in
the mean square over all space.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_out {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖L.wholePacket φ c t x - PhyslibColdAtoms.Scattering.freePacket (L.outMomenta φ) c t x‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.packet_in_every_cone`

**Where the atoms are found, in any direction**: the probability in a cone tends to that of the momenta
`outMomenta` in it. In the directions of the beam this includes the interference of the beam with the
scattered atoms.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_in_every_cone {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) {C : Set PhyslibColdAtoms.Scattering.Space3}
  (hC : PhyslibColdAtoms.Scattering.IsCone C) :
  Filter.Tendsto
    (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in C, ‖L.wholePacket φ c t x‖ ^ 2)
    Filter.atTop
    (nhds
      ((2 * Real.pi) ^ 3 * ∫ (K : PhyslibColdAtoms.Scattering.Space3) in C, ‖L.outMomenta φ K‖ ^ 2))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hC : PhyslibColdAtoms.Scattering.IsCone C`
