# A packet of finite width scattered by a hard sphere

Module `PhyslibColdAtoms.Scattering.EvenPacket`, source [`PhyslibColdAtoms/Scattering/EvenPacket.lean`](../../../PhyslibColdAtoms/Scattering/EvenPacket.lean).

## Overview

A radial incoming packet has only the s-wave. For a hard sphere of radius `R` the outgoing
amplitude at wave number `k` is the incident one times `exp(-2ikR)`. The variation in this
phase across a packet matters. For an explicit packet of positive weight we prove that no
single complex multiple of the incoming packet can reproduce the outgoing one in L².

## Key results

* `LongTail.outMomenta_even` gives equal outgoing amplitudes at opposite momenta for every
  even incident beam.
* `LongTail.outMomenta_radial` computes the outgoing amplitude from the s-wave.
* `hardSphere_outMomenta_radial` evaluates this multiplier for a hard sphere.
* `shellBeam_isPacket` and `shellBeam_weight_lower` give a packet supported away from zero
  with squared L² norm at least `1/64`.
* `shellBeam_rayBounds` and `shellBeam_out_rayBounds` bound the amplitude and its first two
  radial derivatives by 400 before the collision and 484 afterwards.
* `shellBeam_no_constant_phase` and `shellBeam_scattered_pos` show that the collision
  changes this packet in L².

## Hypotheses

The s-wave projection uses a central potential bounded outside its core with a tail bounded
by `D/r⁶` at large radii. The example has a hard core of radius one, zero potential beyond
it, and a radial beam supported in `1/8 ≤ |K| ≤ 3/8`, inside the band used for the
settling estimate. Its unnormalised amplitude is twice continuously differentiable.

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta_even`

Inversion preserves an even beam through a collision with a central potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outMomenta_even (L : PhyslibColdAtoms.Scattering.LongTail)
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (he : ∀ (K : PhyslibColdAtoms.Scattering.Space3), θ (-K) = θ K)
  (K : PhyslibColdAtoms.Scattering.Space3) : L.outMomenta θ (-K) = L.outMomenta θ K
```

Hypotheses:

- `he : ∀ (K : PhyslibColdAtoms.Scattering.Space3), θ (-K) = θ K`

### `PhyslibColdAtoms.Scattering.LongTail.outMomenta_radial`

For a radial beam only the s-wave contributes to the scattered part.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outMomenta_radial {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → θ K = θ K') (hk : 0 < k)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  L.outMomenta θ (k • ↑n) = (1 + 2 * Complex.I * ↑k * L.amplitude k) * θ (k • ↑n)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → θ K = θ K'`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.hardSphere_outMomenta_radial`

The exact hard sphere multiplier of any radial packet at positive wave number.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_outMomenta_radial {R k : ℝ} (hR : 0 ≤ R)
  {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → θ K = θ K') (hk : 0 < k)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange
          (PhyslibColdAtoms.Scattering.hardSphere R hR)).outMomenta
      θ (k • ↑n) =
    Complex.exp (-(2 * ↑(k * R) * Complex.I)) * θ (k • ↑n)
```

Hypotheses:

- `hR : 0 ≤ R`
- `hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → θ K = θ K'`
- `hk : 0 < k`

## A packet of finite width

### `PhyslibColdAtoms.Scattering.shellBeam`

A twice continuously differentiable radial beam centred at `|K| = 1/4`. Its value is
`(max 0 (1 - (8|K| - 2)²))³`.

```lean
def PhyslibColdAtoms.Scattering.shellBeam (K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def shellBeam (K : Space3) : ℂ := profile ‖K‖
```

### `PhyslibColdAtoms.Scattering.shellBeam_even`

Opposite momenta have equal incident amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_even (K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.shellBeam (-K) = PhyslibColdAtoms.Scattering.shellBeam K
```

### `PhyslibColdAtoms.Scattering.shellBeam_smooth`

The amplitude has two continuous derivatives, including at the origin and the
edges of its support.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_smooth : ContDiff ℝ 2 PhyslibColdAtoms.Scattering.shellBeam
```

### `PhyslibColdAtoms.Scattering.shellBeam_isPacket`

The incident beam lies inside the band from one eighth to one half.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_isPacket :
  PhyslibColdAtoms.Scattering.IsPacket (1 / 8) (1 / 2) PhyslibColdAtoms.Scattering.shellBeam
```

### `PhyslibColdAtoms.Scattering.shellBeam_rayBounds`

The first two radial derivatives of the incident amplitude are bounded by 20 and 400.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_rayBounds :
  PhyslibColdAtoms.Scattering.RayBounds 400 PhyslibColdAtoms.Scattering.shellBeam
```

### `PhyslibColdAtoms.Scattering.shellBeam_out_rayBounds`

For the outgoing packet the hard sphere phase increases the bounds on the first two
radial derivatives to 22 and `4 + 2·2·20 + 400 = 484`.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_out_rayBounds :
  PhyslibColdAtoms.Scattering.RayBounds 484
    ((PhyslibColdAtoms.Scattering.LongTail.ofShortRange
          (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).outMomenta
      PhyslibColdAtoms.Scattering.shellBeam)
```

### `PhyslibColdAtoms.Scattering.shellBeam_weight_lower`

The annulus from `3/16` to `5/16` alone gives this lower bound. On it the amplitude
is at least `(3/4)³`.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_weight_lower :
  1 / 64 ≤ ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖PhyslibColdAtoms.Scattering.shellBeam K‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.shellBeam_weight_pos`

The incident packet has positive L² weight.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_weight_pos :
  0 < ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖PhyslibColdAtoms.Scattering.shellBeam K‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.shellBeam_no_constant_phase`

Two radii inside the beam pick up distinct phases. By continuity, the
outgoing and incoming packets differ in L² even after an arbitrary constant rescaling.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_no_constant_phase (z : ℂ) :
  0 <
    ∫ (K : PhyslibColdAtoms.Scattering.Space3),
      ‖(PhyslibColdAtoms.Scattering.LongTail.ofShortRange
                  (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).outMomenta
              PhyslibColdAtoms.Scattering.shellBeam K -
            z * PhyslibColdAtoms.Scattering.shellBeam K‖ ^
        2
```

### `PhyslibColdAtoms.Scattering.shellBeam_scattered_pos`

The scattered part alone has strictly positive L² weight.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_scattered_pos :
  0 <
    ∫ (K : PhyslibColdAtoms.Scattering.Space3),
      ‖(PhyslibColdAtoms.Scattering.LongTail.ofShortRange
                (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).scatteredMomenta
            PhyslibColdAtoms.Scattering.shellBeam K‖ ^
        2
```
