# How fast a free packet leaves a place

Module `PhyslibColdAtoms.Scattering.FreeDecay`, source [`PhyslibColdAtoms/Scattering/FreeDecay.lean`](../../../PhyslibColdAtoms/Scattering/FreeDecay.lean).

## Overview

A free packet `Ψ(x, t) = ∫ θ(K) e^{iK·x} e^{-ic|K|²t} dK` without slow atoms leaves every bounded region. If the
amplitude `θ` has two slopes along each ray from the origin, two integrations by parts over the energy give
`|Ψ(x, t)| ≤ C M (1 + |x|)²/t²`, where `M` bounds the amplitude and its two slopes.

## Key results

* `RayBounds` : an amplitude with two bounded slopes along each ray.
* `IsPacket.norm_freePacket_le` : **the packet leaves every place at least as fast as `1/t²`**.
* `RayBounds.axis_mul` : the same for the slopes of the packet in space.

## Hypotheses

The amplitude is zero except for wave numbers from `k₁ > 0` to `k₂`. No slope in the direction of `K` across the rays is
needed.

### `PhyslibColdAtoms.Scattering.RayBounds`

**An amplitude with two slopes along each ray** from the origin. `M` bounds it and both slopes.

```lean
structure PhyslibColdAtoms.Scattering.RayBounds (M : ℝ) (θ : PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure RayBounds (M : ℝ) (θ : Space3 → ℂ) : Prop where
  smooth : ∀ n : Direction, ContDiff ℝ 2 fun r : ℝ => θ (r • (n : Space3))
  size : ∀ K, ‖θ K‖ ≤ M
  slope : ∀ (n : Direction) r, ‖deriv (fun r : ℝ => θ (r • (n : Space3))) r‖ ≤ M
  slope₂ : ∀ (n : Direction) r, ‖deriv (deriv fun r : ℝ => θ (r • (n : Space3))) r‖ ≤ M
```

## A. One ray

### `PhyslibColdAtoms.Scattering.hasDerivAt_energyPhase`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_energyPhase (c t k : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.energyPhase c t)
    (-(2 * Complex.I * ↑c * ↑t) * ↑k * PhyslibColdAtoms.Scattering.energyPhase c t k) k
```

### `PhyslibColdAtoms.Scattering.integral_energyPhase_parts`

One integration by parts over the energy.

```lean
theorem PhyslibColdAtoms.Scattering.integral_energyPhase_parts {c t k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (hc : c ≠ 0)
  (ht : t ≠ 0) {a b b' : ℝ → ℂ} (hab : ∀ r ∈ Set.Icc k₁ k₂, a r = ↑r * b r)
  (hb : ∀ r ∈ Set.Icc k₁ k₂, HasDerivAt b (b' r) r) (hb' : ContinuousOn b' (Set.Icc k₁ k₂))
  (e₁ : b k₁ = 0) (e₂ : b k₂ = 0) :
  ∫ (r : ℝ) in k₁..k₂, PhyslibColdAtoms.Scattering.energyPhase c t r * a r =
    (2 * Complex.I * ↑c * ↑t)⁻¹ *
      ∫ (r : ℝ) in k₁..k₂, PhyslibColdAtoms.Scattering.energyPhase c t r * b' r
```

Hypotheses:

- `hk : k₁ ≤ k₂`
- `hc : c ≠ 0`
- `ht : t ≠ 0`
- `hab : ∀ r ∈ Set.Icc k₁ k₂, a r = ↑r * b r`
- `hb : ∀ r ∈ Set.Icc k₁ k₂, HasDerivAt b (b' r) r`
- `hb' : ContinuousOn b' (Set.Icc k₁ k₂)`
- `e₁ : b k₁ = 0`
- `e₂ : b k₂ = 0`

### `PhyslibColdAtoms.Scattering.eq_zero_at_ends`

A continuous function that is zero outside a range is zero at its ends.

```lean
theorem PhyslibColdAtoms.Scattering.eq_zero_at_ends {k₁ k₂ : ℝ} (h0 : 0 < k₁) (hk : k₁ ≤ k₂) {p : ℝ → ℂ}
  (hp : Continuous p) (hs : ∀ (r : ℝ), 0 < r → r ∉ Set.Icc k₁ k₂ → p r = 0) : p k₁ = 0 ∧ p k₂ = 0
```

Hypotheses:

- `h0 : 0 < k₁`
- `hk : k₁ ≤ k₂`
- `hp : Continuous p`
- `hs : ∀ (r : ℝ), 0 < r → r ∉ Set.Icc k₁ k₂ → p r = 0`

### `PhyslibColdAtoms.Scattering.norm_integral_ray_le`

Two integrations by parts along a ray. `p` is the amplitude with the phase of the place.

```lean
theorem PhyslibColdAtoms.Scattering.norm_integral_ray_le {c t k₁ k₂ M : ℝ} (h0 : 0 < k₁) (hk : k₁ ≤ k₂)
  (hc : 0 < c) (ht : 0 < t) {p : ℝ → ℂ} (hp : ContDiff ℝ 2 p)
  (hs : ∀ (r : ℝ), 0 < r → r ∉ Set.Icc k₁ k₂ → p r = 0) (b0 : ∀ (r : ℝ), ‖p r‖ ≤ M)
  (b1 : ∀ (r : ℝ), ‖deriv p r‖ ≤ M) (b2 : ∀ (r : ℝ), ‖deriv (deriv p) r‖ ≤ M) :
  ‖∫ (r : ℝ) in k₁..k₂, PhyslibColdAtoms.Scattering.energyPhase c t r * (↑r ^ 2 * p r)‖ ≤
    (1 + 1 / k₁ + 1 / k₁ ^ 2) * M * (k₂ - k₁) / (4 * c ^ 2 * t ^ 2)
```

Hypotheses:

- `h0 : 0 < k₁`
- `hk : k₁ ≤ k₂`
- `hc : 0 < c`
- `ht : 0 < t`
- `hp : ContDiff ℝ 2 p`
- `hs : ∀ (r : ℝ), 0 < r → r ∉ Set.Icc k₁ k₂ → p r = 0`
- `b0 : ∀ (r : ℝ), ‖p r‖ ≤ M`
- `b1 : ∀ (r : ℝ), ‖deriv p r‖ ≤ M`
- `b2 : ∀ (r : ℝ), ‖deriv (deriv p) r‖ ≤ M`

## B. All rays

### `PhyslibColdAtoms.Scattering.decay`

The constant in the decay of a free packet.

```lean
def PhyslibColdAtoms.Scattering.decay (c k₁ k₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def decay (c k₁ k₂ : ℝ) : ℝ := Real.pi * (1 + 1 / k₁ + 1 / k₁ ^ 2) * (k₂ - k₁) / c ^ 2
```

### `PhyslibColdAtoms.Scattering.IsPacket.decay_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.decay_nonneg {k₁ k₂ c : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ) :
  0 ≤ PhyslibColdAtoms.Scattering.decay c k₁ k₂
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.freePacket_rays`

The free packet, one ray after the other.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.freePacket_rays {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (c t : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.freePacket θ c t x =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (r : ℝ) in k₁..k₂,
        PhyslibColdAtoms.Scattering.energyPhase c t r *
          (↑r ^ 2 *
            (θ (r • ↑n) *
              Complex.exp
                (Complex.I * ↑(r * inner ℝ (↑n) x)))) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.norm_freePacket_le`

**A free packet without slow atoms leaves every place at least as fast as `1/t²`.**

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.norm_freePacket_le {k₁ k₂ c M : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hc : 0 < c) (hθ : PhyslibColdAtoms.Scattering.RayBounds M θ) {t : ℝ} (ht : 0 < t)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.freePacket θ c t x‖ ≤
    PhyslibColdAtoms.Scattering.decay c k₁ k₂ * M * ((1 + ‖x‖) ^ 2 / t ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hc : 0 < c`
- `hθ : PhyslibColdAtoms.Scattering.RayBounds M θ`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.IsPacket.axis_mul`

The amplitude of the slope of the packet along an axis.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.axis_mul {k₁ k₂ : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (i : Fin 3) : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ fun K => Complex.I * ↑(K.ofLp i) * θ K
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`

### `PhyslibColdAtoms.Scattering.IsPacket.axis_bounds`

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.axis_bounds {k₁ k₂ M : ℝ}
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hθ : PhyslibColdAtoms.Scattering.RayBounds M θ) (i : Fin 3) :
  PhyslibColdAtoms.Scattering.RayBounds ((k₂ + 2) * M) fun K => Complex.I * ↑(K.ofLp i) * θ K
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hθ : PhyslibColdAtoms.Scattering.RayBounds M θ`
