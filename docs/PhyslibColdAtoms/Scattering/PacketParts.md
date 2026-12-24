# A colliding wave packet

Module `PhyslibColdAtoms.Scattering.PacketParts`, source [`PhyslibColdAtoms/Scattering/PacketParts.lean`](../../../PhyslibColdAtoms/Scattering/PacketParts.lean).

## Overview

A packet of relative motion of two atoms is a sum of the exact scattering waves `ψ_K` of all wave
vectors `K`, each with an amplitude `φ(K)` and the phase of its energy,
`Ψ(x, t) = ∫ φ(K) ψ_K(x) e^{-ic|K|²t} dK` with `c = ħ/2m_r`. Each `ψ_K` is a plane wave, an outgoing wave
`f e^{ikr}/r` and a rest, and so is the packet. At late and at early times the energies of the rest
average out, and only the free packet and the scattered one are left.

## Key results

* `IsPacket`, `LongTail.packet`, `freePacket`, `LongTail.scatteredPacket` : the packets.
* `LongTail.packet_eq` : the colliding packet is the free one, the scattered one and a rest.
* `LongTail.tendsto_rest` : **the rest disappears**, `∫ |Ψ - Ψ_free - Ψ_scattered|² → 0` beyond the core.

## Hypotheses

The potential is that of `LongTail`: a core with the wave zero on it, a bounded potential that may
jump, and `|U| ≤ D/r⁶` from some distance on. The amplitudes `φ` are continuous and zero except for
wave numbers from `k₁ > 0` to `k₂`.

### `PhyslibColdAtoms.Scattering.shell`

The wave vectors with lengths from `k₁` to `k₂`.

```lean
def PhyslibColdAtoms.Scattering.shell (k₁ k₂ : ℝ) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def shell (k₁ k₂ : ℝ) : Set Space3 := {K | ‖K‖ ∈ Icc k₁ k₂}
```

### `PhyslibColdAtoms.Scattering.isClosed_shell`

```lean
theorem PhyslibColdAtoms.Scattering.isClosed_shell (k₁ k₂ : ℝ) :
  IsClosed (PhyslibColdAtoms.Scattering.shell k₁ k₂)
```

### `PhyslibColdAtoms.Scattering.isCompact_shell`

```lean
theorem PhyslibColdAtoms.Scattering.isCompact_shell (k₁ k₂ : ℝ) :
  IsCompact (PhyslibColdAtoms.Scattering.shell k₁ k₂)
```

### `PhyslibColdAtoms.Scattering.IsPacket`

**A packet of relative motion**: `φ(K)` is the amplitude of the wave vector `K`, continuous, and
zero except for lengths from `k₁ > 0` to `k₂`.

```lean
structure PhyslibColdAtoms.Scattering.IsPacket (k₁ k₂ : ℝ) (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure IsPacket (k₁ k₂ : ℝ) (φ : Space3 → ℂ) : Prop where
  pos : 0 < k₁
  le : k₁ ≤ k₂
  continuous : Continuous φ
  range : ∀ K, K ∉ shell k₁ k₂ → φ K = 0
```

### `PhyslibColdAtoms.Scattering.superpose`

The waves `w_K` with the amplitudes `φ(K)`, each with the phase of its energy after the time `t`.

```lean
def PhyslibColdAtoms.Scattering.superpose (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ)
  (w : PhyslibColdAtoms.Scattering.Space3 → ℂ) : ℂ
```

Definition:

```lean
noncomputable def superpose (φ : Space3 → ℂ) (c t : ℝ) (w : Space3 → ℂ) : ℂ :=
  ∫ K, energyPhase c t ‖K‖ * (φ K * w K)
```

### `PhyslibColdAtoms.Scattering.IsPacket.integrable`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.integrable {k₁ k₂ : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  MeasureTheory.Integrable φ MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.IsPacket.integrable_mul`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.integrable_mul {k₁ k₂ : ℝ}
  {φ w : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)) :
  MeasureTheory.Integrable (fun K => φ K * w K) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)`

### `PhyslibColdAtoms.Scattering.IsPacket.integrable_phase`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.integrable_phase {k₁ k₂ c t : ℝ}
  {φ w : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)) :
  MeasureTheory.Integrable (fun K => PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * (φ K * w K))
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)`

### `PhyslibColdAtoms.Scattering.IsPacket.superpose_add`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.superpose_add {k₁ k₂ c t : ℝ}
  {φ w v : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂))
  (hv : ContinuousOn v (PhyslibColdAtoms.Scattering.shell k₁ k₂)) :
  (PhyslibColdAtoms.Scattering.superpose φ c t fun K => w K + v K) =
    PhyslibColdAtoms.Scattering.superpose φ c t w + PhyslibColdAtoms.Scattering.superpose φ c t v
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)`
- `hv : ContinuousOn v (PhyslibColdAtoms.Scattering.shell k₁ k₂)`

### `PhyslibColdAtoms.Scattering.IsPacket.superpose_congr`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.superpose_congr {k₁ k₂ c t : ℝ}
  {φ w v : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hwv : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, w K = v K) :
  PhyslibColdAtoms.Scattering.superpose φ c t w = PhyslibColdAtoms.Scattering.superpose φ c t v
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hwv : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, w K = v K`

### `PhyslibColdAtoms.Scattering.IsPacket.norm_superpose_le`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.norm_superpose_le {k₁ k₂ c t : ℝ}
  {φ w : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {B : ℝ} (hB : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, ‖w K‖ ≤ B) :
  ‖PhyslibColdAtoms.Scattering.superpose φ c t w‖ ≤
    B * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hB : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, ‖w K‖ ≤ B`

### `PhyslibColdAtoms.Scattering.IsPacket.tendsto_superpose`

At late and at early times the energies average out.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.tendsto_superpose {k₁ k₂ c : ℝ}
  {φ w : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)) (hc : c ≠ 0) :
  Filter.Tendsto (fun t => PhyslibColdAtoms.Scattering.superpose φ c t w) (Filter.cocompact ℝ)
    (nhds 0)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hw : ContinuousOn w (PhyslibColdAtoms.Scattering.shell k₁ k₂)`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.IsPacket.continuousOn_superpose`

A superposition of continuous waves is continuous.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.continuousOn_superpose {k₁ k₂ c t : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {W : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {s : Set PhyslibColdAtoms.Scattering.Space3} (hs : IsOpen s)
  (h1 : ∀ x ∈ s, ContinuousOn (fun K => W K x) (PhyslibColdAtoms.Scattering.shell k₁ k₂))
  (h2 : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, ContinuousOn (W K) s)
  {B : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hB : ContinuousOn B s)
  (h3 : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, ∀ x ∈ s, ‖W K x‖ ≤ B x) :
  ContinuousOn (fun x => PhyslibColdAtoms.Scattering.superpose φ c t fun K => W K x) s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hs : IsOpen s`
- `h1 : ∀ x ∈ s, ContinuousOn (fun K => W K x) (PhyslibColdAtoms.Scattering.shell k₁ k₂)`
- `h2 : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, ContinuousOn (W K) s`
- `hB : ContinuousOn B s`
- `h3 : ∀ K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂, ∀ x ∈ s, ‖W K x‖ ≤ B x`

### `PhyslibColdAtoms.Scattering.freePacket`

The free packet: plane waves with the amplitudes `φ(K)`.

```lean
def PhyslibColdAtoms.Scattering.freePacket (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ)
  (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def freePacket (φ : Space3 → ℂ) (c t : ℝ) (x : Space3) : ℂ :=
  superpose φ c t fun K => Complex.exp (Complex.I * (inner ℝ K x : ℝ))
```

### `PhyslibColdAtoms.Scattering.IsPacket.continuous_freePacket`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.continuous_freePacket {k₁ k₂ c : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) : Continuous (PhyslibColdAtoms.Scattering.freePacket φ c t)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.packet`

**The colliding packet**: the exact waves of the two atoms with the amplitudes `φ(K)`. Here
`c = ħ/2m_r`, so that `ħ²K²/2m_r` is the energy `ħcK²` of the wave `K`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.packet (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  ℂ
```

Definition:

```lean
noncomputable def packet (x : Space3) : ℂ :=
  superpose φ c t fun K => L.waveInSpace ‖K‖ (‖K‖⁻¹ • K) x
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteredPacket`

**The scattered packet**: the outgoing waves `f e^{ikr}/r` with the same amplitudes.

```lean
def PhyslibColdAtoms.Scattering.LongTail.scatteredPacket (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  ℂ
```

Definition:

```lean
noncomputable def scatteredPacket (x : Space3) : ℂ :=
  superpose φ c t fun K => L.outgoing ‖K‖ (‖K‖⁻¹ • K) x
```

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_outgoing`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_outgoing
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) :
  ContinuousOn (fun K => L.outgoing ‖K‖ (‖K‖⁻¹ • K) x) (PhyslibColdAtoms.Scattering.shell k₁ k₂)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_outgoing_place`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_outgoing_place
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {K : PhyslibColdAtoms.Scattering.Space3}
  (hK : K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂) :
  ContinuousOn (L.outgoing ‖K‖ (‖K‖⁻¹ • K)) {x | x ≠ 0}
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hK : K ∈ PhyslibColdAtoms.Scattering.shell k₁ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.packet_eq`

The colliding packet is the free one, the scattered one and a rest.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_eq {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c t D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) :
  L.packet φ c t x =
    PhyslibColdAtoms.Scattering.freePacket φ c t x + L.scatteredPacket φ c t x +
      PhyslibColdAtoms.Scattering.superpose φ c t fun K => L.rest ‖K‖ (‖K‖⁻¹ • K) x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.integrableOn_rest`

The difference to the free and the scattered packet is square integrable.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrableOn_rest {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) :
  MeasureTheory.IntegrableOn
    (fun x =>
      ‖L.packet φ c t x -
            (PhyslibColdAtoms.Scattering.freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^
        2)
    {x | L.core < ‖x‖} MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_rest`

**At late times the colliding packet is the free packet plus the scattered one**, and at early
times too: the probability of the difference, over all space beyond the core, tends to zero.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_rest {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : c ≠ 0) {T : Filter ℝ} [T.IsCountablyGenerated] (hT : T ≤ Filter.cocompact ℝ) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
        ‖L.packet φ c t x -
              (PhyslibColdAtoms.Scattering.freePacket φ c t x + L.scatteredPacket φ c t x)‖ ^
          2)
    T (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : c ≠ 0`
- `[T.IsCountablyGenerated]`
- `hT : T ≤ Filter.cocompact ℝ`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_scatteredPacket`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_scatteredPacket
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (t : ℝ) :
  ContinuousOn (L.scatteredPacket φ c t) {x | x ≠ 0}
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_packet`

The packet is continuous beyond the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_packet {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) : ContinuousOn (L.packet φ c t) {x | L.core < ‖x‖}
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
