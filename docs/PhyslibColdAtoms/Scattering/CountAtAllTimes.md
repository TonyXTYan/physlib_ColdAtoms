# The number of atoms is the same at every time of a collision

Module `PhyslibColdAtoms.Scattering.CountAtAllTimes`, source [`PhyslibColdAtoms/Scattering/CountAtAllTimes.lean`](../../../PhyslibColdAtoms/Scattering/CountAtAllTimes.lean).

## Overview

`AtomsConserved` compares long before a collision with long after it. Here the count is followed through
the collision itself. At every distance the exact packet is the sum of its partial waves, which do not mix
over the directions (`LegendreProjections`), and each of them keeps its atoms (`RadialCount`).

## Key results

* `lintegral_sq_tsum` : the squares of partial waves that do not mix add up.
* `LongTail.packet_ray` : the packet on a sphere as the sum of its partial waves.
* `LongTail.integral_norm_sq_wholePacket` : **`∫ |Ψ(x, t)|² d³x = (2π)³ ∫ |φ|²` at every time `t`**, with a
  hard core and the whole `1/r⁶` tail.
* `LongTail.integral_norm_sq_wholePacket_sub` : two packets stay as far apart as they start.
* `LongTail.eq_of_wholePacket_eq` : **the packet at one time fixes the whole flight**.

## Hypotheses

Those of `PacketParts`: packets of the exact scattering waves, with continuous amplitudes and momenta in a
bounded range away from zero. The last two results compare such packets with each other. A solution of the
equation of motion that is not known to be such a packet is not covered.

## A. Partial waves over all directions

### `PhyslibColdAtoms.Scattering.lintegral_sq_tsum`

**Partial waves that do not mix add up**: the square of a sum over all directions is the sum of the squares.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_sq_tsum {f : ℕ → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {M : ℕ → ℝ} (hc : ∀ (l : ℕ), Continuous (f l))
  (hb : ∀ (l : ℕ) (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖f l n‖ ≤ M l) (hM : Summable M)
  (h0 :
    ∀ (l m : ℕ),
      l ≠ m →
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
            f l n * (starRingEnd ℂ) (f m n) ∂PhyslibColdAtoms.Scattering.solidAngle =
          0) :
  ∫⁻ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖∑' (l : ℕ), f l n‖ₑ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∑' (l : ℕ),
      ∫⁻ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖f l n‖ₑ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hc : ∀ (l : ℕ), Continuous (f l)`
- `hb : ∀ (l : ℕ) (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖f l n‖ ≤ M l`
- `hM : Summable M`
- `h0 : ∀ (l m : ℕ), l ≠ m → ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), f l n * (starRingEnd ℂ) (f m n) ∂PhyslibColdAtoms.Scattering.solidAngle = 0`

## B. The partial waves of a packet

### `PhyslibColdAtoms.Scattering.LongTail.waveWeight`

The factor of the partial wave `l` in the wave in space.

```lean
def PhyslibColdAtoms.Scattering.LongTail.waveWeight (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def waveWeight (l : ℕ) (k : ℝ) : ℂ := (2 * l + 1) * Complex.I ^ l / (L.farFactor l k * k)
```

### `PhyslibColdAtoms.Scattering.LongTail.partWeight`

The amplitudes of the partial wave `l` of a packet in the direction `n`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.partWeight (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (l : ℕ) (n : ↑PhyslibColdAtoms.Scattering.Direction)
  (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def partWeight (φ : Space3 → ℂ) (l : ℕ) (n : Direction) (K : Space3) : ℂ :=
  φ K * L.waveWeight l ‖K‖ * (legendre l (inner ℝ (n : Space3) (‖K‖⁻¹ • K)) : ℝ)
```

### `PhyslibColdAtoms.Scattering.LongTail.spaceTerm_ray`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.spaceTerm_ray {L : PhyslibColdAtoms.Scattering.LongTail}
  (l : ℕ) (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ} (hr : 0 < r) :
  ↑r * L.spaceTerm k e l (r • ↑n) =
    L.waveWeight l k * ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ (↑n) e)) *
      ↑(L.radial l k r)
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.LongTail.exists_waveWeight_bound`

One summable bound for the partial waves at a distance, for all energies of the packet.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_waveWeight_bound
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {r : ℝ} (hr : L.core < r) :
  ∃ m, Summable m ∧ ∀ (l : ℕ), ∀ k ∈ Set.Icc k₁ k₂, ‖L.waveWeight l k * ↑(L.radial l k r)‖ ≤ m l
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_waveWeight`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_waveWeight
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (l : ℕ) : ContinuousOn (L.waveWeight l) (Set.Ioi 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.integrable_waveWeight`

The amplitudes without the direction are integrable.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrable_waveWeight
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (l : ℕ) :
  MeasureTheory.Integrable (fun K => φ K * L.waveWeight l ‖K‖) MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.partWeight_eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.partWeight_eq_zero {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {k₁ k₂ : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (l : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) {K : PhyslibColdAtoms.Scattering.Space3}
  (hK : K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂) : L.partWeight φ l n K = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hK : K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.abs_unit_le`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_unit_le (n : ↑PhyslibColdAtoms.Scattering.Direction)
  (K : PhyslibColdAtoms.Scattering.Space3) : |inner ℝ (↑n) (‖K‖⁻¹ • K)| ≤ 1
```

### `PhyslibColdAtoms.Scattering.LongTail.integrable_partWeight`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrable_partWeight
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (l : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  MeasureTheory.Integrable (L.partWeight φ l n) MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.packet_ray`

**The packet at the distance `r` is the sum of its partial waves**, with one bound for all directions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.packet_ray {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {r : ℝ} (hr : L.core < r) (t : ℝ) :
  ∃ M,
    Summable M ∧
      (∀ (l : ℕ) (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖L.waveAt l (L.partWeight φ l n) c t r‖ ≤ M l) ∧
        ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ↑r * L.packet φ c t (r • ↑n) = ∑' (l : ℕ), L.waveAt l (L.partWeight φ l n) c t r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hr : L.core < r`

## C. All partial waves together

### `PhyslibColdAtoms.Scattering.LongTail.continuous_waveAt_direction`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_waveAt_direction
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (l : ℕ) {r : ℝ} (hr : L.core < r) (t : ℝ) :
  Continuous fun n => L.waveAt l (L.partWeight φ l n) c t r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.LongTail.integral_waveAt_mul_conj`

Two different partial waves of the packet have nothing in common at any distance.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_waveAt_mul_conj
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {l m : ℕ} (hlm : l ≠ m) {r : ℝ}
  (hr : L.core < r) (t : ℝ) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      L.waveAt l (L.partWeight φ l n) c t r *
        (starRingEnd ℂ)
          (L.waveAt m (L.partWeight φ m n) c t r) ∂PhyslibColdAtoms.Scattering.solidAngle =
    0
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hlm : l ≠ m`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.LongTail.aestronglyMeasurable_waveAt`

The partial waves are measurable in the distance and the direction together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.aestronglyMeasurable_waveAt
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (l : ℕ) (t : ℝ) :
  MeasureTheory.AEStronglyMeasurable (fun y => L.waveAt l (L.partWeight φ l y.2) c t y.1)
    ((MeasureTheory.volume.restrict (Set.Ioi L.core)).prod PhyslibColdAtoms.Scattering.solidAngle)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.integral_wholePacket_eq`

The square of the exact packet over all of space, as a sum over its partial waves.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_wholePacket_eq
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (t : ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholePacket φ c t x‖ ^ 2 =
    (∑' (l : ℕ),
        ∫⁻ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ∫⁻ (r : ℝ) in Set.Ioi L.core,
            ‖L.waveAt l (L.partWeight φ l n) c t r‖ₑ ^
              2 ∂PhyslibColdAtoms.Scattering.solidAngle).toReal
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_wholePacket`

**The number of atoms is the same at every time of the collision**: with a hard core and the whole tail,
`∫ |Ψ(x, t)|² d³x = (2π)³ ∫ |φ|²` for every `t`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_wholePacket
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c) (t : ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholePacket φ c t x‖ ^ 2 =
    (2 * Real.pi) ^ 3 * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.wholePacket_sub`

The difference of two packets is the packet of the difference.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.wholePacket_sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ)
  (t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  L.wholePacket (fun K => φ K - χ K) c t x = L.wholePacket φ c t x - L.wholePacket χ c t x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ`

### `PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_wholePacket_sub`

**Two packets stay as far apart as they start**, at every time of the collision.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_wholePacket_sub
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ) (hc : 0 < c) (t : ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholePacket φ c t x - L.wholePacket χ c t x‖ ^ 2 =
    (2 * Real.pi) ^ 3 * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K - χ K‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.eq_of_wholePacket_eq`

**The packet at one time fixes the whole flight**: two packets that agree at one time have the same
momentum amplitudes, and so agree at all times.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eq_of_wholePacket_eq {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ)
  (hc : 0 < c) {t : ℝ} (ht : L.wholePacket φ c t =ᵐ[MeasureTheory.volume] L.wholePacket χ c t) :
  φ = χ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `h' : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ`
- `hc : 0 < c`
- `ht : L.wholePacket φ c t =ᵐ[MeasureTheory.volume] L.wholePacket χ c t`
