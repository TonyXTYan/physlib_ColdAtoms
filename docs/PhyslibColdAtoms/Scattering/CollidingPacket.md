# The collision of a wave packet

Module `PhyslibColdAtoms.Scattering.CollidingPacket`, source [`PhyslibColdAtoms/Scattering/CollidingPacket.lean`](../../../PhyslibColdAtoms/Scattering/CollidingPacket.lean).

## Overview

Two atoms come in as a packet of relative motion with the momentum amplitudes `φ(K)`. Long before the
collision the exact packet is the free one. Long after it, it is the free one plus an outgoing wave
with the amplitude `f` of the stationary scattering wave. In directions into which no atom flew before,
the atoms found afterwards are counted by `|f|²`.

## Key results

* `LongTail.packet_before` : before the collision, `∫ |Ψ - Ψ_free|² → 0`.
* `LongTail.packet_after` : after it, `∫ |Ψ - Ψ_free - Ψ_scattered|² → 0`.
* `LongTail.packet_in_cone` : **where the atoms are found**, `2π ∫ |k² ∫ φ(ke) f(k, e → n) dΩ(e)|² dk`
  per solid angle.
* `IsPacket.freePacket_cone` : a free packet leaves every direction that none of its momenta has.

## Hypotheses

Those of `PacketParts`. The integrals go over all space beyond the core. The exact packet solves the
equation of motion by `PacketEquation`. Not proved: that it is the only solution with this start. The
directions of the beam, where the beam interferes with the scattered atoms, are in `OutMomenta`.

## A. Two families of waves that come close have the same probability

### `PhyslibColdAtoms.Scattering.tendsto_sq_of_sub`

If the difference of two families of waves disappears, their probabilities have the same limit.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_sq_of_sub.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {T : Filter ℝ} {f g : ℝ → α → ℂ} {ℓ : ℝ}
  (hm : ∀ (t : ℝ), MeasureTheory.AEStronglyMeasurable (f t) μ)
  (hi : ∀ (t : ℝ), MeasureTheory.Integrable (fun x => ‖f t x - g t x‖ ^ 2) μ)
  (hg : ∀ (t : ℝ), MeasureTheory.Integrable (fun x => ‖g t x‖ ^ 2) μ)
  (h1 : Filter.Tendsto (fun t => ∫ (x : α), ‖f t x - g t x‖ ^ 2 ∂μ) T (nhds 0))
  (h2 : Filter.Tendsto (fun t => ∫ (x : α), ‖g t x‖ ^ 2 ∂μ) T (nhds ℓ)) :
  (∀ (t : ℝ), MeasureTheory.Integrable (fun x => ‖f t x‖ ^ 2) μ) ∧
    Filter.Tendsto (fun t => ∫ (x : α), ‖f t x‖ ^ 2 ∂μ) T (nhds ℓ)
```

Hypotheses:

- `hm : ∀ (t : ℝ), MeasureTheory.AEStronglyMeasurable (f t) μ`
- `hi : ∀ (t : ℝ), MeasureTheory.Integrable (fun x => ‖f t x - g t x‖ ^ 2) μ`
- `hg : ∀ (t : ℝ), MeasureTheory.Integrable (fun x => ‖g t x‖ ^ 2) μ`
- `h1 : Filter.Tendsto (fun t => ∫ (x : α), ‖f t x - g t x‖ ^ 2 ∂μ) T (nhds 0)`
- `h2 : Filter.Tendsto (fun t => ∫ (x : α), ‖g t x‖ ^ 2 ∂μ) T (nhds ℓ)`

## B. The free packet

### `PhyslibColdAtoms.Scattering.IsPacket.freePacket_eq`

The free packet as a free wave with the spectrum `φ(2πw)`.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.freePacket_eq {c : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.freePacket φ c t x =
    (2 * Real.pi) ^ 3 •
      PhyslibColdAtoms.TimeOfFlight.wave (2 * c) 1 0 (fun w => φ ((2 * Real.pi) • w)) x t
```

### `PhyslibColdAtoms.Scattering.IsPacket.freePacket_cone`

**An empty direction stays empty** for the free packet.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.freePacket_cone {k₁ k₂ c : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) {C : Set PhyslibColdAtoms.Scattering.Space3}
  (hC : PhyslibColdAtoms.Scattering.IsCone C) (h0 : ∀ K ∈ C, φ K = 0) :
  (∀ (t : ℝ),
      MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2)
        MeasureTheory.volume) ∧
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in C,
          ‖PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2)
      Filter.atTop (nhds 0)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hC : PhyslibColdAtoms.Scattering.IsCone C`
- `h0 : ∀ K ∈ C, φ K = 0`

## C. Before and after the collision

### `PhyslibColdAtoms.Scattering.LongTail.packet_before`

**Before the collision the packet is the free one**: the exact waves with the amplitudes `φ(K)`
describe two atoms that come in with the momentum distribution `|φ|²`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_before {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
        ‖L.packet φ c t x - PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2)
    Filter.atBot (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.packet_after`

**After the collision it is the free packet plus the outgoing wave with the amplitude `f`.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_after {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
        ‖L.packet φ c t x -
              (PhyslibColdAtoms.Scattering.freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.packet_in_cone`

**Where the atoms are found**: in any cone of directions into which no atom flew before the
collision, the probability after it is `2π ∫ |k² ∫ φ(ke) f(k, e → n) dΩ(e)|² dk` per solid angle, with
the amplitude `f` of the partial-wave series.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_in_cone {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) {C : Set PhyslibColdAtoms.Scattering.Space3}
  (hC : PhyslibColdAtoms.Scattering.IsCone C) (h0 : ∀ K ∈ C, φ K = 0) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in C ∩ {x | L.core < ‖x‖}, ‖L.packet φ c t x‖ ^ 2)
    Filter.atTop
    (nhds
      (∫ (n : ↑PhyslibColdAtoms.Scattering.Direction) in {n | ↑n ∈ C},
        2 * Real.pi *
          ∫ (k : ℝ) in k₁..k₂, ‖L.haloAmplitude φ n k‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hC : PhyslibColdAtoms.Scattering.IsCone C`
- `h0 : ∀ K ∈ C, φ K = 0`
