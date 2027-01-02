# The Bell test on a colliding Gaussian packet

Module `PhyslibColdAtoms.Scattering.GaussianBell`, source [`PhyslibColdAtoms/Scattering/GaussianBell.lean`](../../../PhyslibColdAtoms/Scattering/GaussianBell.lean).

## Overview

A Gaussian packet has atoms of the beam in every direction, so the two directions of a Bell test are never free of
them. This file extends the Bell test of `CollisionBell` to every continuous square-integrable amplitude `φ`, and
bounds what these atoms cost. In a direction `n` the pair has the amplitude `φ(kn) + g(n)`: the beam, and the
scattered atoms with `g ≈ -(ik/2π) a ∫ φ(ke) dΩ(e)` for a slow pair with the scattering length `a`. If the beam's
amplitude in the two directions is at most `β` times `|g|`, the best `S` is `2√2 (1 - 2β²/(1 - β)²)` or more, up to
an error as small as one likes for a slow pair.

## Key results

* `momenta_freeFlight` : the momenta of a free packet with any square-integrable amplitude.
* `LongTail.tendsto_momenta_flight` : **the momenta of the atoms after the collision**, for every
  square-integrable amplitude.
* `LongTail.tendsto_flight_bellS`, `LongTail.flight_chsh` : **`S` settles**, to its value for `φ_out`.
* `LongTail.flight_chsh_small` : small selections in two directions.
* `LongTail.norm_scatteredMomenta_sub_le'` : the scattered atoms are spread nearly evenly over the directions.
* `LongTail.chsh_outMomenta_ge` : the bound on `S` with the beam's atoms in the two directions.
* `SixTail.flight_chsh_near_max` : slow pairs, with the beam's share `β` measured against the scattering length.
* `SixTail.gaussian_chsh` : a Gaussian packet about the wave vector `kn₀` has
  `β = 2(sk)² e^{-(sk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))`.
* `SixTail.gaussian_chsh_near_max` : **`S > 2√2 - δ` for a Gaussian packet** that is slow and has a narrow enough
  spread of momenta, in any two directions other than the beam's.

## Hypotheses

Those of `AllPackets` and `CollisionBell`: a core with the wave zero on it, a bounded potential, `|U| ≤ D/r⁶` from
some distance on, ideal pulses long after the collision, one pair in each trial, and a total momentum that is a
separate factor of the wave (`PairBell` allows any correlation). The Gaussian packet is centred on the collision (`x₀ = 0`). For the last three results
the scattering length is not zero and the wave at zero energy has no resonance (`outerSin 0 ≠ 0`).

## A. The momenta of any square-integrable packet

### `PhyslibColdAtoms.Scattering.momenta_freeFlight`

**The momenta of a free packet** with any square-integrable amplitude `g` are `g(K) e^{-ic|K|²t}`.

```lean
theorem PhyslibColdAtoms.Scattering.momenta_freeFlight (c t : ℝ)
  (g : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  ∀ᵐ (K : PhyslibColdAtoms.Scattering.Space3),
    PhyslibColdAtoms.Scattering.momenta (↑↑((PhyslibColdAtoms.Scattering.freeFlight c t) g)) K =
      PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * ↑↑g K
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta_flight`

**The momenta of the atoms after the collision**, for every square-integrable amplitude `f`: they settle to those
of the free packet with the amplitude `S f`, where `S` is the scattering operator.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta_flight
  {L : PhyslibColdAtoms.Scattering.LongTail} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  Filter.Tendsto
    (fun t =>
      ∫ (K : PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.momenta
                (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f)) K -
              PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ *
                ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f) K‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta_outMomenta`

The same for a continuous amplitude, with the formula for `φ_out`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta_outMomenta
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (hφ : Continuous φ) (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) :
  Filter.Tendsto
    (fun t =>
      ∫ (K : PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.momenta
                (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
                      (MeasureTheory.MemLp.toLp φ h2)))
                K -
              PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * L.outMomenta φ K‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hφ : Continuous φ`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_outMomenta`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_outMomenta {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hφ : Continuous φ)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (L.outMomenta φ) 2 MeasureTheory.volume
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hφ : Continuous φ`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`

## B. The Bell test

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_flight_bellS`

**`S` settles after the collision** for every continuous square-integrable amplitude, a Gaussian among them.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_flight_bellS {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (hφ : Continuous φ)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3)
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
  (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.Scattering.echoCHSH c t
        (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
              (MeasureTheory.MemLp.toLp φ h2)))
        p p' B a₀ a₁ b₀ b₁)
    Filter.atTop
    (nhds
      (PhyslibQuantumMechanics.Bell.bellS
        (fun φA φB =>
          PhyslibColdAtoms.Scattering.packetCorr (MeasureTheory.volume.restrict B)
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) (fun x => L.outMomenta φ (p + x))
            fun x => L.outMomenta φ (p' + x))
        a₀ a₁ b₀ b₁))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hφ : Continuous φ`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)`

### `PhyslibColdAtoms.Scattering.LongTail.flight_chsh`

**The best value of `S`** is `2√2` times the contrast of `outMomenta`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (hφ : Continuous φ)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) {α : ℝ}
  (hα :
    α =
      PhyslibColdAtoms.Scattering.branchPhase (MeasureTheory.volume.restrict B)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.Scattering.echoCHSH c t
        (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
              (MeasureTheory.MemLp.toLp φ h2)))
        p p' B α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4))
    Filter.atTop
    (nhds
      (2 * √2 *
        PhyslibColdAtoms.Scattering.visibility (MeasureTheory.volume.restrict B)
          (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hφ : Continuous φ`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hα : α = PhyslibColdAtoms.Scattering.branchPhase (MeasureTheory.volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)`

### `PhyslibColdAtoms.Scattering.LongTail.exists_packet_near`

Near a wave number `k > 0` a continuous amplitude is the same as a packet on a range of energies.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_packet_near {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (hφ : Continuous φ) {k : ℝ} (hk : 0 < k) :
  ∃ k₁ k₂ χ,
    PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ χ ∧
      k ∈ Set.Icc k₁ k₂ ∧
        ∀ (K : PhyslibColdAtoms.Scattering.Space3),
          ‖K‖ ∈ Set.Icc (k / 2) (2 * k) →
            χ K = φ K ∧
              L.outMomenta χ K = L.outMomenta φ K ∧ L.scatteredMomenta χ K = L.scatteredMomenta φ K
```

Hypotheses:

- `hφ : Continuous φ`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.flight_chsh_small`

**Small selections in two directions**: `S` comes as close as one likes to its value for the amplitudes
`φ_out(kn)` and `φ_out(kn')`, the beam's atoms in these directions included.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_chsh_small {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c) (hφ : Continuous φ)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {k : ℝ} (hk : 0 < k)
  {n n' : ↑PhyslibColdAtoms.Scattering.Direction} (h0 : L.outMomenta φ (k • ↑n) ≠ 0) {«δ» : ℝ}
  (hδ : 0 < «δ») :
  ∃ η₀ > 0,
    ∀ η ∈ Set.Ioo 0 η₀,
      ∃ α,
        ∀ᶠ (t : ℝ) in Filter.atTop,
          PhyslibColdAtoms.Scattering.directionCHSH (fun n => L.outMomenta φ (k • ↑n)) n n' - «δ» <
            PhyslibColdAtoms.Scattering.echoCHSH c t
              (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t)
                    (MeasureTheory.MemLp.toLp φ h2)))
              (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
              (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hφ : Continuous φ`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hk : 0 < k`
- `h0 : L.outMomenta φ (k • ↑n) ≠ 0`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.LongTail.norm_scatteredMomenta_sub_le'`

The scattered atoms are spread nearly evenly, for any continuous amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_scatteredMomenta_sub_le'
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hφ : Continuous φ) {k A ρ : ℝ}
  {f₀ : ℂ} (hk : 0 < k) (hρ : 0 ≤ ρ)
  (hf :
    ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ ρ * ‖f₀‖)
  (hA :
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
      A *
        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖L.scatteredMomenta φ (k • ↑m) - PhyslibColdAtoms.Scattering.evenShare f₀ φ k‖ ≤
    A * ρ * ‖PhyslibColdAtoms.Scattering.evenShare f₀ φ k‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hφ : Continuous φ`
- `hk : 0 < k`
- `hρ : 0 ≤ ρ`
- `hf : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ ρ * ‖f₀‖`
- `hA : ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤ A * ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖`

### `PhyslibColdAtoms.Scattering.LongTail.chsh_outMomenta_ge`

**What the beam's atoms in the two directions cost**: if the amplitude hardly changes over the packet and the
directions, `|f - f₀| ≤ ρ|f₀|`, the beam does not cancel in the sum over its directions, `∫ |φ| ≤ A |∫ φ|`, and the
beam's amplitude in the two directions is at most `β` times the one of the scattered atoms, then
`S ≥ 2√2 (1 - 2ε²/(1 - ε)²)` with `ε = Aρ + β`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.chsh_outMomenta_ge {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hφ : Continuous φ) {k A ρ β : ℝ} {f₀ : ℂ}
  (hk : 0 < k) (hf₀ : f₀ ≠ 0) (hρ : 0 ≤ ρ)
  (hf :
    ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ ρ * ‖f₀‖)
  (hb :
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≠
      0)
  (hA :
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
      A *
        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖)
  (hβ : 0 ≤ A * ρ + β) (hs : A * ρ + β < 1) {n n' : ↑PhyslibColdAtoms.Scattering.Direction}
  (hn : ‖φ (k • ↑n)‖ ≤ β * ‖PhyslibColdAtoms.Scattering.evenShare f₀ φ k‖)
  (hn' : ‖φ (k • ↑n')‖ ≤ β * ‖PhyslibColdAtoms.Scattering.evenShare f₀ φ k‖) :
  L.outMomenta φ (k • ↑n) ≠ 0 ∧
    2 * √2 * (1 - 2 * (A * ρ + β) ^ 2 / (1 - (A * ρ + β)) ^ 2) ≤
      PhyslibColdAtoms.Scattering.directionCHSH (fun n => L.outMomenta φ (k • ↑n)) n n'
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hφ : Continuous φ`
- `hk : 0 < k`
- `hf₀ : f₀ ≠ 0`
- `hρ : 0 ≤ ρ`
- `hf : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ ρ * ‖f₀‖`
- `hb : ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≠ 0`
- `hA : ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤ A * ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖`
- `hβ : 0 ≤ A * ρ + β`
- `hs : A * ρ + β < 1`
- `hn : ‖φ (k • ↑n)‖ ≤ β * ‖PhyslibColdAtoms.Scattering.evenShare f₀ φ k‖`
- `hn' : ‖φ (k • ↑n')‖ ≤ β * ‖PhyslibColdAtoms.Scattering.evenShare f₀ φ k‖`

## C. Slow pairs

### `PhyslibColdAtoms.Scattering.exists_small_share`

A small enough share of the beam costs `S` less than `δ/2`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_small_share {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ β, 0 < β ∧ β < 1 ∧ 2 * √2 - «δ» / 2 < 2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2)
```

Hypotheses:

- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.exists_slow`

**How slow is slow enough**: below some `k₀` the amplitude is so nearly the same for all beams and directions, and so
nearly as large as `|a|`, that both together cost `S` less than `δ/2`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_slow {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {β «δ» : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < «δ») :
  ∃ ρ k₀,
    0 < ρ ∧
      ρ < 1 ∧
        0 ≤ |A| * ρ + β / (1 - ρ) ∧
          |A| * ρ + β / (1 - ρ) < 1 ∧
            2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - «δ» / 2 <
                2 * √2 * (1 - 2 * (|A| * ρ + β / (1 - ρ)) ^ 2 / (1 - (|A| * ρ + β / (1 - ρ))) ^ 2) ∧
              ((1 + (|A| * ρ + β / (1 - ρ))) / (1 - (|A| * ρ + β / (1 - ρ)))) ^ 2 ≤
                  22 / 21 * ((1 + β) / (1 - β)) ^ 2 ∧
                20 / 21 * (1 - β) ≤ (1 - ρ) * (1 - (|A| * ρ + β / (1 - ρ))) ∧
                  0 < k₀ ∧
                    ∀ k ∈ Set.Ioo 0 k₀,
                      L.amplitude k ≠ 0 ∧
                        (1 - ρ) * |L.scatteringLength| < ‖L.amplitude k‖ ∧
                          ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction),
                            ‖L.fullAmplitude k (↑e) n - L.amplitude k‖ ≤ ρ * ‖L.amplitude k‖
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.flight_chsh_near_max`

**Slow pairs, with the beam's atoms in the two directions**: if the beam's amplitude there is at most `β < 1`
times the one of the scattered atoms, `(k|a|/2π) |∫ φ(ke) dΩ(e)|` with the scattering length `a`, then for every
`δ > 0` a slow enough pair gives `S > 2√2 (1 - 2β²/(1 - β)²) - δ`, for all small enough selections and late enough
times.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.flight_chsh_near_max {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {β «δ» : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c : ℝ},
      Continuous φ →
        ∀ (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (hc : 0 < c),
          ∀ k ∈ Set.Ioo 0 k₀,
            ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                  φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≠
                0 →
              ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                    ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
                  A *
                    ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                        φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ →
                ∀ (n n' : ↑PhyslibColdAtoms.Scattering.Direction),
                  ‖φ (k • ↑n)‖ ≤
                      β *
                        (k / (2 * Real.pi) *
                          (|L.scatteringLength| *
                            ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                                φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖)) →
                    ‖φ (k • ↑n')‖ ≤
                        β *
                          (k / (2 * Real.pi) *
                            (|L.scatteringLength| *
                              ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                                  φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖)) →
                      ∃ η₀ > 0,
                        ∀ η ∈ Set.Ioo 0 η₀,
                          ∃ α,
                            ∀ᶠ (t : ℝ) in Filter.atTop,
                              2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - «δ» <
                                PhyslibColdAtoms.Scattering.echoCHSH c t
                                  (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ hc t)
                                        (MeasureTheory.MemLp.toLp φ h2)))
                                  (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                                  (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < «δ»`

## D. The Gaussian packet

### `PhyslibColdAtoms.Scattering.gaussianPacket_ray`

On the sphere through its centre a Gaussian amplitude is `e^{-(sk)²|e - n₀|²}`.

```lean
theorem PhyslibColdAtoms.Scattering.gaussianPacket_ray (s : ℝ) {k : ℝ} (hk : 0 < k)
  (n₀ e : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.gaussianPacket s (k • ↑n₀) 0 (k • ↑e) =
    ↑(Real.exp (-((s * k) ^ 2 * ‖↑e - ↑n₀‖ ^ 2)))
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.integral_gaussianPacket_ray`

The Gaussian beam summed over its directions.

```lean
theorem PhyslibColdAtoms.Scattering.integral_gaussianPacket_ray {s k : ℝ} (hs : 0 < s) (hk : 0 < k)
  (n₀ : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.gaussianPacket s (k • ↑n₀) 0
        (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ↑(Real.pi * (1 - Real.exp (-(4 * (s * k) ^ 2))) / (s * k) ^ 2)
```

Hypotheses:

- `hs : 0 < s`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.SixTail.gaussian_chsh`

**The Bell test on a colliding Gaussian packet** about the wave vector `kn₀`, with the amplitude
`e^{-s²|K - kn₀|²}`. In a direction `n` the beam has the share `2(sk)² e^{-(sk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))`
of the amplitude of the scattered atoms. If this is at most `β < 1` in both directions, a slow enough pair gives
`S > 2√2 (1 - 2β²/(1 - β)²) - δ`.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.gaussian_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {β «δ» : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction),
        2 * (s * k) ^ 2 * Real.exp (-((s * k) ^ 2 * ‖↑n - ↑n₀‖ ^ 2)) ≤
            β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) →
          2 * (s * k) ^ 2 * Real.exp (-((s * k) ^ 2 * ‖↑n' - ↑n₀‖ ^ 2)) ≤
              β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (s * k) ^ 2)))) →
            ∃ η₀ > 0,
              ∀ η ∈ Set.Ioo 0 η₀,
                ∃ α,
                  ∀ᶠ (t : ℝ) in Filter.atTop,
                    2 * √2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - «δ» <
                      PhyslibColdAtoms.Scattering.echoCHSH c t
                        (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ hc t)
                              (PhyslibColdAtoms.Scattering.gaussian hs (k • ↑n₀) 0)))
                        (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
                        (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hβ : 0 ≤ β`
- `hβ1 : β < 1`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.gaussian_chsh_near_max`

**`S > 2√2 - δ` for a Gaussian packet**: for every `δ > 0`, a pair that is slow enough and has a narrow enough
spread of momenta (`s` large) breaks the Bell inequality this strongly, in any two directions other than the beam's.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.gaussian_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction),
        n ≠ n₀ →
          n' ≠ n₀ →
            ∃ s₀ > 0,
              ∀ {s c : ℝ} (hs : 0 < s) (hc : 0 < c),
                s₀ < s →
                  ∃ η₀ > 0,
                    ∀ η ∈ Set.Ioo 0 η₀,
                      ∃ α,
                        ∀ᶠ (t : ℝ) in Filter.atTop,
                          2 * √2 - «δ» <
                            PhyslibColdAtoms.Scattering.echoCHSH c t
                              (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight ⋯ ⋯ hc t)
                                    (PhyslibColdAtoms.Scattering.gaussian hs (k • ↑n₀) 0)))
                              (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
                              (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
