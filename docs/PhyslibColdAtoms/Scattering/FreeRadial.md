# The radial sine integral for a free packet

Module `PhyslibColdAtoms.Scattering.FreeRadial`, source [`PhyslibColdAtoms/Scattering/FreeRadial.lean`](../../../PhyslibColdAtoms/Scattering/FreeRadial.lean).

## Overview

In a spherically symmetric state only the s-wave contributes to the angular
integral. Multiplying the resulting wave by the radius cancels the denominator
of the spherical Bessel function and leaves the sine transform.

## Key results

* `integral_radial_planeWave` gives the exact angular average of a plane wave.
* `IsPacket.integral_radial_kernel` separates the angular and radial integrals.
* `IsPacket.freePacket_radial` evaluates the reduced wave at every positive radius.

## Hypotheses

The continuous momentum amplitude is constant on each sphere and supported in
a bounded band away from zero. The kinetic coefficient is one.

### `PhyslibColdAtoms.Scattering.IsPacket.integral_radial_kernel`

Only the average of the kernel over each sphere contributes to a radial packet.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.integral_radial_kernel {k₁ k₂ : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K') (t : ℝ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) {F : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hi :
    MeasureTheory.Integrable
      (fun K => PhyslibColdAtoms.Scattering.energyPhase 1 t ‖K‖ * (φ K * F K))
      MeasureTheory.volume) :
  ∫ (K : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.energyPhase 1 t ‖K‖ * (φ K * F K) =
    ∫ (k : ℝ) in Set.Ioc k₁ k₂,
      PhyslibColdAtoms.Scattering.energyPhase 1 t k * φ (k • ↑n) * ↑k ^ 2 *
        ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          F (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K'`
- `hi : MeasureTheory.Integrable (fun K => PhyslibColdAtoms.Scattering.energyPhase 1 t ‖K‖ * (φ K * F K)) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.integral_radial_planeWave`

Integrating a plane wave over all propagation directions retains the zeroth term
of its partial-wave expansion.

```lean
theorem PhyslibColdAtoms.Scattering.integral_radial_planeWave {x : ℝ} (hx : 0 < x)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      Complex.exp (Complex.I * ↑(x * inner ℝ ↑e ↑n)) ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * ↑Real.pi * ↑(Real.sin x / x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.IsPacket.freePacket_radial`

A radial free wave is given by the sine integral of the amplitude times the
wave number. The factor `r` absorbs the radial Jacobian in the squared norm.

```lean
theorem PhyslibColdAtoms.Scattering.IsPacket.freePacket_radial {k₁ k₂ : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K') {r : ℝ}
  (hr : 0 < r) (t : ℝ) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ↑r * PhyslibColdAtoms.Scattering.freePacket φ 1 t (r • ↑n) =
    4 * ↑Real.pi *
      ∫ (k : ℝ) in Set.Ioc k₁ k₂,
        PhyslibColdAtoms.Scattering.energyPhase 1 t k * φ (k • ↑n) * ↑k * ↑(Real.sin (k * r))
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hrad : ∀ (K K' : PhyslibColdAtoms.Scattering.Space3), ‖K‖ = ‖K'‖ → φ K = φ K'`
- `hr : 0 < r`
