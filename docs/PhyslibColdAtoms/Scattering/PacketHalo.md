# Where a colliding wave packet goes

Module `PhyslibColdAtoms.Scattering.PacketHalo`, source [`PhyslibColdAtoms/Scattering/PacketHalo.lean`](../../../PhyslibColdAtoms/Scattering/PacketHalo.lean).

## Overview

Along each ray the scattered packet is a packet of outgoing waves with the amplitude
`A_n(k) = k² ∫ φ(ke) f(k, e → n) dΩ(e)` (`LongTail.haloAmplitude`), where `φ` is the packet and `f` the
scattering amplitude with all partial waves. So the probability to find it in a cone of directions `n`
tends to `∫ dΩ 2π ∫ |A_n(k)|² dk`.

## Key results

* `LongTail.scatteredPacket_ray` : along a ray it is `RadialPacket.outPacket` divided by `r`.
* `LongTail.tendsto_scattered_late` : **how many atoms go into each direction**.
* `LongTail.tendsto_scattered_early` : before the collision there is no scattered packet.
* `LongTail.norm_haloAmplitude_sub_le` : **a narrow beam measures `|f|²`**, with an error bound.

## Hypotheses

Those of `PacketParts`. The cone is any measurable set of directions (`IsCone`).

### `PhyslibColdAtoms.Scattering.IsCone`

A cone: a set in space that depends on the direction alone.

```lean
structure PhyslibColdAtoms.Scattering.IsCone (C : Set PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
structure IsCone (C : Set Space3) : Prop where
  measurable : MeasurableSet C
  smul_mem_iff : ∀ x : Space3, ∀ r : ℝ, 0 < r → (r • x ∈ C ↔ x ∈ C)
```

### `PhyslibColdAtoms.Scattering.isCone_univ`

```lean
theorem PhyslibColdAtoms.Scattering.isCone_univ : PhyslibColdAtoms.Scattering.IsCone Set.univ
```

### `PhyslibColdAtoms.Scattering.LongTail.haloAmplitude`

**The amplitude for atoms with the wave number `k` in the direction `n`**:
`k² ∫ φ(ke) f(k, e → n) dΩ(e)`, summed over the directions `e` of the packet.

```lean
def PhyslibColdAtoms.Scattering.LongTail.haloAmplitude (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (n : ↑PhyslibColdAtoms.Scattering.Direction)
  (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def haloAmplitude (L : LongTail) (φ : Space3 → ℂ) (n : Direction) (k : ℝ) : ℂ :=
  (k ^ 2 : ℝ) * ∫ e : Direction, φ (k • (e : Space3)) * L.fullAmplitude k e n ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.LongTail.norm_ray`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_ray {r : ℝ} (hr : 0 < r)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ‖r • ↑n‖ = r
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.LongTail.unit_ray`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.unit_ray {r : ℝ} (hr : 0 < r)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ‖r • ↑n‖⁻¹ • r • ↑n = ↑n
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.LongTail.amplitude_facts`

One bound for the amplitude, and its continuity in the wave number and in each direction.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.amplitude_facts {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  ∃ H,
    0 ≤ H ∧
      (∀ k ∈ Set.Icc k₁ k₂,
          ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n‖ ≤ H) ∧
        (∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction),
            ContinuousOn (fun k => L.fullAmplitude k (↑e) n) (Set.Icc k₁ k₂)) ∧
          ∀ k ∈ Set.Icc k₁ k₂,
            ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
              Continuous fun e => L.fullAmplitude k (↑e) n
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.haloAmplitude_facts`

It is continuous in the wave number, and bounded for all directions at once.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.haloAmplitude_facts {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  (∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ContinuousOn (L.haloAmplitude φ n) (Set.Icc k₁ k₂)) ∧
    ∃ M,
      0 ≤ M ∧
        ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ∀ k ∈ Set.Icc k₁ k₂, ‖L.haloAmplitude φ n k‖ ≤ M
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.scatteredPacket_ray`

**Along a ray the scattered packet is a packet of outgoing waves.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredPacket_ray {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c t D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ} (hr : 0 < r) :
  L.scatteredPacket φ c t (r • ↑n) =
    PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ (L.haloAmplitude φ n) t r / ↑r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.LongTail.integral_scatteredPacket`

The scattered packet in a cone beyond the core, as an integral over the directions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_scatteredPacket
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c t D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {C : Set PhyslibColdAtoms.Scattering.Space3}
  (hC : PhyslibColdAtoms.Scattering.IsCone C) :
  MeasureTheory.IntegrableOn (fun x => ‖L.scatteredPacket φ c t x‖ ^ 2) (C ∩ {x | L.core < ‖x‖})
      MeasureTheory.volume ∧
    MeasureTheory.AEStronglyMeasurable
        (fun n =>
          ∫ (r : ℝ) in Set.Ioi L.core,
            ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^ 2)
        (PhyslibColdAtoms.Scattering.solidAngle.restrict {n | ↑n ∈ C}) ∧
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in C ∩ {x | L.core < ‖x‖},
          ‖L.scatteredPacket φ c t x‖ ^ 2 =
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction) in {n | ↑n ∈ C},
          ∫ (r : ℝ) in Set.Ioi L.core,
            ‖PhyslibColdAtoms.Scattering.outPacket c k₁ k₂ (L.haloAmplitude φ n) t r‖ ^
              2 ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hC : PhyslibColdAtoms.Scattering.IsCone C`

### `PhyslibColdAtoms.Scattering.LongTail.norm_haloAmplitude_sub_le`

**A narrow beam measures `|f|²`**: if `f` hardly changes over the packet, `‖f - f₀‖ ≤ δ`, the
amplitude in the direction `n` is `f₀ k² ∫ φ(ke) dΩ(e)`, up to `δ k² ∫ |φ(ke)| dΩ(e)`. This is a small part of
it if the beam does not cancel in the sum over its directions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_haloAmplitude_sub_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {f₀ : ℂ} {«δ» k : ℝ}
  (n : ↑PhyslibColdAtoms.Scattering.Direction) (hk : k ∈ Set.Icc k₁ k₂)
  (hδ :
    ∀ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      φ (k • ↑e) ≠ 0 → ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ «δ») :
  ‖L.haloAmplitude φ n k -
        f₀ *
          (↑(k ^ 2) *
            ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle)‖ ≤
    «δ» *
      (k ^ 2 *
        ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hk : k ∈ Set.Icc k₁ k₂`
- `hδ : ∀ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ (k • ↑e) ≠ 0 → ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ «δ»`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_scattered_late`

**How many atoms go into each direction**: at late times the scattered packet holds
`2π ∫ |k² ∫ φ(ke) f(k, e → n) dΩ(e)|² dk` per solid angle in the direction `n`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_scattered_late
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c)
  {C : Set PhyslibColdAtoms.Scattering.Space3} (hC : PhyslibColdAtoms.Scattering.IsCone C) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in C ∩ {x | L.core < ‖x‖},
        ‖L.scatteredPacket φ c t x‖ ^ 2)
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

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_scattered_early`

Before the collision there is no scattered packet.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_scattered_early
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
        ‖L.scatteredPacket φ c t x‖ ^ 2)
    Filter.atBot (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
