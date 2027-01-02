# The radial packet outside a hard sphere

Module `PhyslibColdAtoms.Scattering.SphereRadial`, source [`PhyslibColdAtoms/Scattering/SphereRadial.lean`](../../../PhyslibColdAtoms/Scattering/SphereRadial.lean).

## Overview

An incoming packet depending only on the size of the momentum has no partial
waves beyond the s-wave. Outside the unit sphere the reduced wave at wave
number `k` is proportional to `exp(-ik) sin(k(r-1))`. Its inward component
agrees with the incident wave and its outward component has the phase `exp(-2ik)`.
Integrating over `k` gives the exact packet at any time.

## Key results

* `ShortRange.farFactor_ofShortRange` matches the two descriptions of a
  potential of finite range.
* `hardSphere_radial_factor` evaluates the s-wave with its normalisation.
* `LongTail.wholePacket_radial` projects a radial packet onto the s-wave.
* `hardSphere_wholePacket_radial` gives a single integral for the packet.

## Hypotheses

The incoming amplitude is continuous, radial and supported in a bounded band of
wave numbers away from zero. The general projection assumes a central potential
bounded outside its core and bounded in magnitude by `D/r⁶` from some radius on.
The example has a sphere of radius one, zero potential outside it and kinetic
coefficient one.

### `PhyslibColdAtoms.Scattering.ShortRange.farFactor_ofShortRange`

The limiting complex coefficient agrees with the coefficient calculated
at the boundary of a potential of positive finite range.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.farFactor_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hR : 0 < S.range) {k : ℝ} (hk : 0 < k) (l : ℕ) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).farFactor l k =
    ↑(S.waveCos l k) - Complex.I * ↑(S.waveSin l k)
```

Hypotheses:

- `hR : 0 < S.range`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.hardSphere_radial_factor`

The s-wave coefficient times the radial wave and the polar Jacobian.
The normalisation retains an incoming component of unchanged phase.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_radial_factor {k r : ℝ} (hk : 0 < k) (hr : 1 ≤ r) :
  have L :=
    PhyslibColdAtoms.Scattering.LongTail.ofShortRange (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯);
  ↑k ^ 2 * (L.waveWeight 0 k * ↑(L.radial 0 k r)) =
    ↑k * Complex.exp (-↑k * Complex.I) * ↑(Real.sin (k * (r - 1)))
```

Hypotheses:

- `hk : 0 < k`
- `hr : 1 ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.wholePacket_radial`

The interacting packet of a radial incident amplitude reduces to one integral
over the s-wave and the incident band of wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.wholePacket_radial {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K') (t : ℝ) {r : ℝ}
  (hr : L.core < r) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ↑r * L.wholePacket φ 1 t (r • ↑n) =
    4 * ↑Real.pi *
      ∫ (k : ℝ) in Set.Ioc k₁ k₂,
        PhyslibColdAtoms.Scattering.energyPhase 1 t k * φ (k • ↑n) *
          (↑k ^ 2 * (L.waveWeight 0 k * ↑(L.radial 0 k r)))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K'`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.hardSphere_wholePacket_radial`

The exact exterior packet of the unit hard sphere for every radial input
in a bounded band of positive wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_wholePacket_radial {k₁ k₂ : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K') (t : ℝ) {r : ℝ}
  (hr : 1 < r) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ↑r *
      (PhyslibColdAtoms.Scattering.LongTail.ofShortRange
            (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).wholePacket
        φ 1 t (r • ↑n) =
    4 * ↑Real.pi *
      ∫ (k : ℝ) in Set.Ioc k₁ k₂,
        PhyslibColdAtoms.Scattering.energyPhase 1 t k * φ (k • ↑n) * ↑k *
            Complex.exp (-↑k * Complex.I) *
          ↑(Real.sin (k * (r - 1)))
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K'`
- `hr : 1 < r`
