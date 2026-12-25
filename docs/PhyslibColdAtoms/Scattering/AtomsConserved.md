# No atoms are lost in the collision

Module `PhyslibColdAtoms.Scattering.AtomsConserved`, source [`PhyslibColdAtoms/Scattering/AtomsConserved.lean`](../../../PhyslibColdAtoms/Scattering/AtomsConserved.lean).

## Overview

Two atoms with a hard core and the whole tail `|U| ≤ D/r⁶` collide as a wave packet with the momentum
amplitudes `φ`. Afterwards they have the amplitudes `φ_out = φ + φ_sc` of `OutMomenta`. The two parts
interfere in the directions of the beam, and there the beam loses exactly the atoms that are scattered
out of it: `∫ |φ_out|² = ∫ |φ|²`. The scattering operator keeps the norm.

## Key results

* `LongTail.im_partialAmplitude` : `Im f_l = k|f_l|²` for every wave, with the core and the whole tail.
* `LongTail.optical_theorem` : `σ = ∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`, with every partial wave.
* `LongTail.integral_norm_sq_outMomenta_sphere` : the balance at each energy.
* `LongTail.integral_norm_sq_outMomenta` : **no atoms are lost**, `∫ |φ_out|² = ∫ |φ|²`.
* `LongTail.beam_loss` : what is missing from the beam is what is found in all other directions.
* `LongTail.atoms_before`, `LongTail.atoms_after` : the probability to find the exact packet anywhere
  beyond the core tends to the same number long before and long after the collision.

## Hypotheses

Those of `PacketParts`: a packet with momenta in a bounded range away from zero. The statements in time
are limits `t → ±∞`. That the exact packet holds the same number of atoms at every time in between is
not shown here, nor that every packet after the collision comes from one before it.

### `PhyslibColdAtoms.Scattering.IsPacket.integrable_norm_sq`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.integrable_norm_sq {k₁ k₂ : ℝ}
  {χ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ) :
  MeasureTheory.Integrable (fun K => ‖χ K‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ`

## A. Every partial wave keeps its atoms

### `PhyslibColdAtoms.Scattering.LongTail.im_partialAmplitude`

**The optical theorem of each wave**, with the core and the whole tail: `Im f_l = k|f_l|²`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.im_partialAmplitude {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  (L.partialAmplitude l k).im = k * ‖L.partialAmplitude l k‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.optical_theorem`

**The optical theorem in space**: a beam of the wavenumber `k` scatters into all directions together
`σ = ∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.optical_theorem {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  (e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖L.fullAmplitude k (↑e) n‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi / k * (L.fullAmplitude k (↑e) e).im
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

## B. The packet after the collision

### `PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_outMomenta_sphere`

On every sphere of momenta the beam and the scattered atoms hold what the beam held before.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_outMomenta_sphere
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hk : 0 < k) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖L.outMomenta φ (k • ↑n)‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖φ (k • ↑n)‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_outMomenta`

**No atoms are lost**: `∫ |φ_out|² = ∫ |φ|²`, the beam and the scattered atoms together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_outMomenta
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) :
  ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖L.outMomenta φ K‖ ^ 2 =
    ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.beam_loss`

**What the beam loses is what is scattered out of it**: with the beam in the directions `C`, the atoms
missing there are those found in all other directions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.beam_loss {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  {C : Set PhyslibColdAtoms.Scattering.Space3} (hC : MeasurableSet C) (h0 : ∀ K ∉ C, φ K = 0) :
  (∫ (K : PhyslibColdAtoms.Scattering.Space3) in C, ‖φ K‖ ^ 2) -
      ∫ (K : PhyslibColdAtoms.Scattering.Space3) in C, ‖L.outMomenta φ K‖ ^ 2 =
    ∫ (K : PhyslibColdAtoms.Scattering.Space3) in Cᶜ, ‖L.scatteredMomenta φ K‖ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hC : MeasurableSet C`
- `h0 : ∀ K ∉ C, φ K = 0`

### `PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_freePacket`

A free packet holds the same number of atoms at all times.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_norm_sq_freePacket
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c k₁ k₂ : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (t : ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖PhyslibColdAtoms.Scattering.freePacket φ c t x‖ ^ 2 =
    (2 * Real.pi) ^ 3 * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.LongTail.atoms_before`

**Long before the collision** the packet holds the atoms of the beam.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.atoms_before {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholePacket φ c t x‖ ^ 2)
    Filter.atBot (nhds ((2 * Real.pi) ^ 3 * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ^ 2))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.atoms_after`

**Long after the collision as many atoms are found as the beam held**, in all of space.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.atoms_after {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) :
  Filter.Tendsto (fun t => ∫ (x : PhyslibColdAtoms.Scattering.Space3), ‖L.wholePacket φ c t x‖ ^ 2)
    Filter.atTop (nhds ((2 * Real.pi) ^ 3 * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ^ 2))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
