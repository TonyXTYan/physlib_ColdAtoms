# A collision run backwards

Module `PhyslibColdAtoms.Scattering.Backwards`, source [`PhyslibColdAtoms/Scattering/Backwards.lean`](../../../PhyslibColdAtoms/Scattering/Backwards.lean).

## Overview

The equation of motion of two atoms has no direction of time: the complex conjugate of a solution, run
backwards, is again a solution. So the scattering can be undone. The amplitudes `φ` before the collision
become `φ_out` after it, and
`φ_in(K) = θ(K) - (i|K|/2π) ∫ θ(|K|e) f*(|K|, e → K/|K|) dΩ(e)`
are the amplitudes that become a chosen `θ`. So every free packet after a collision comes from exactly one
free packet before it.

## Key results

* `add_scattered_backwards` : on a sphere of momenta, scattering with `f*` undoes scattering with `f`.
* `LongTail.inMomenta`, `LongTail.isPacket_inMomenta` : the amplitudes before the collision that end as `θ`.
* `LongTail.outMomenta_inMomenta`, `LongTail.inMomenta_outMomenta` : one undoes the other.
* `LongTail.existsUnique_incoming` : **every outgoing packet has exactly one incoming one**.
* `LongTail.packet_ends_as` : the packet of exact waves that ends as the free packet `θ`.
* `LongTail.IsFlight.reversed` : a solution run backwards is a solution.
* `LongTail.packet_reversed` : **the packet run backwards is again a packet of exact waves**, and it starts
  with the reversed momenta of the atoms after the collision.
* `LongTail.IsFlight.eq_packet_of_end` : **the free packet long after the collision fixes the whole flight**.

## Hypotheses

Those of `AtomsConserved` for the amplitudes: a core with the wave zero on it, a bounded potential, and
`|U| ≤ D/r⁶` from some distance on; continuous amplitudes that are zero except for wave numbers from `k₁ > 0`
to `k₂`. For solutions in general, those of `OnlySolution`.

## A. One sphere of momenta

### `PhyslibColdAtoms.Scattering.add_scattered_backwards`

**Scattering with `f*` undoes scattering with `f`** on a sphere of momenta.

```lean
theorem PhyslibColdAtoms.Scattering.add_scattered_backwards {f : ℕ → ℂ} {k : ℝ}
  {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖)
  (hk : 0 < k) (hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2) (hg : Continuous g)
  {b : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hb :
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      b n =
        g n -
          Complex.I * ↑k / (2 * ↑Real.pi) *
            ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              g e *
                (starRingEnd ℂ)
                  (PhyslibColdAtoms.Scattering.waveSum f e
                    n) ∂PhyslibColdAtoms.Scattering.solidAngle)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  b n +
      Complex.I * ↑k / (2 * ↑Real.pi) *
        ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          b e * PhyslibColdAtoms.Scattering.waveSum f e n ∂PhyslibColdAtoms.Scattering.solidAngle =
    g n
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`
- `hk : 0 < k`
- `hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2`
- `hg : Continuous g`
- `hb : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), b n = g n - Complex.I * ↑k / (2 * ↑Real.pi) * ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), g e * (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.waveSum f e n) ∂PhyslibColdAtoms.Scattering.solidAngle`

## B. The amplitudes before the collision

### `PhyslibColdAtoms.Scattering.IsPacket.conj`

The complex conjugate amplitudes are a packet too.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.conj {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {k₁ k₂ : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ fun K => (starRingEnd ℂ) (φ K)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.IsPacket.neg`

Reversed momenta are a packet too.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.neg {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {k₁ k₂ : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ fun K => φ (-K)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.inMomenta`

**The amplitudes before the collision that end as `θ`**: the scattering of the conjugate, conjugated.

```lean
def PhyslibColdAtoms.Scattering.LongTail.inMomenta (L : PhyslibColdAtoms.Scattering.LongTail)
  (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def inMomenta (L : LongTail) (θ : Space3 → ℂ) (K : Space3) : ℂ :=
  conj (L.outMomenta (fun K => conj (θ K)) K)
```

### `PhyslibColdAtoms.Scattering.LongTail.inMomenta_smul`

On the sphere `|K| = k` they are the beam `θ` and what `f*` scatters out of it, with a minus sign.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inMomenta_smul {L : PhyslibColdAtoms.Scattering.LongTail}
  (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (n : ↑PhyslibColdAtoms.Scattering.Direction) {k : ℝ}
  (hk : 0 < k) :
  L.inMomenta θ (k • ↑n) =
    θ (k • ↑n) -
      Complex.I * ↑k / (2 * ↑Real.pi) *
        ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          θ (k • ↑e) *
            (starRingEnd ℂ) (L.fullAmplitude k (↑e) n) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.isPacket_inMomenta`

**The amplitudes before the collision are a packet with the same energies.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isPacket_inMomenta {L : PhyslibColdAtoms.Scattering.LongTail}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ (L.inMomenta θ)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta_inMomenta`

**The collision turns `φ_in` into `θ`.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outMomenta_inMomenta {L : PhyslibColdAtoms.Scattering.LongTail}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  L.outMomenta (L.inMomenta θ) = θ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.inMomenta_outMomenta`

**The amplitudes before a collision are recovered from those after it.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inMomenta_outMomenta {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  L.inMomenta (L.outMomenta φ) = φ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.existsUnique_incoming`

**Every outgoing packet has exactly one incoming one**: for all amplitudes `θ` after the collision there
are amplitudes before it that become `θ`, and no others do.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.existsUnique_incoming
  {L : PhyslibColdAtoms.Scattering.LongTail} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  ∃! φ, PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ ∧ L.outMomenta φ = θ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_inMomenta`

The incoming packet holds as many atoms as the outgoing one.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_inMomenta
  {L : PhyslibColdAtoms.Scattering.LongTail} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖L.inMomenta θ K‖ ^ 2 =
    ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖θ K‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.LongTail.packet_ends_as`

**The start that makes a chosen end**: the packet of exact waves with the amplitudes `φ_in` is the free
packet `θ` long after the collision.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_ends_as {L : PhyslibColdAtoms.Scattering.LongTail}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖L.wholePacket (L.inMomenta θ) c t x - PhyslibColdAtoms.Scattering.freePacket θ c t x‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hc : 0 < c`

## C. Backwards in time

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.reversed`

**A solution run backwards is a solution**: with `Ψ(x, t)` also its conjugate `Ψ*(x, -t)`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.reversed {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) :
  L.IsFlight c fun t x => (starRingEnd ℂ) (Ψ (-t) x)
```

Hypotheses:

- `h : L.IsFlight c Ψ`

### `PhyslibColdAtoms.Scattering.LongTail.freePacket_reversed`

The free packet run backwards has the reversed momenta.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.freePacket_reversed
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.freePacket (fun K => (starRingEnd ℂ) (φ (-K))) c t x =
    (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.freePacket φ c (-t) x)
```

### `PhyslibColdAtoms.Scattering.LongTail.packet_out_beyond`

Long after the collision, beyond the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_out_beyond {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
        ‖L.packet φ c t x - PhyslibColdAtoms.Scattering.freePacket (L.outMomenta φ) c t x‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.packet_reversed`

**The packet run backwards is again a packet of exact waves.** It starts with the reversed momenta of the
atoms after the collision, `K ↦ φ_out*(-K)`, and runs through the same places in the opposite order.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_reversed {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) (t : ℝ) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) :
  L.packet (fun K => (starRingEnd ℂ) (L.outMomenta φ (-K))) c t x =
    (starRingEnd ℂ) (L.packet φ c (-t) x)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_packet_of_end`

**The free packet long after the collision fixes the whole flight**: a solution that ends as the free
packet with the amplitudes `θ` is the packet of exact waves that starts with the amplitudes `φ_in`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.eq_packet_of_end
  {L : PhyslibColdAtoms.Scattering.LongTail} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (hΨ : L.IsFlight c Ψ)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) (hc : 0 < c)
  (h0 :
    Filter.Tendsto
      (fun t =>
        ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖},
          ‖Ψ t x - PhyslibColdAtoms.Scattering.freePacket θ c t x‖ ^ 2)
      Filter.atTop (nhds 0))
  (t : ℝ) {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) :
  Ψ t x = L.packet (L.inMomenta θ) c t x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hΨ : L.IsFlight c Ψ`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hc : 0 < c`
- `h0 : Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | L.core < ‖x‖}, ‖Ψ t x - PhyslibColdAtoms.Scattering.freePacket θ c t x‖ ^ 2) Filter.atTop (nhds 0)`
- `hx : L.core < ‖x‖`
