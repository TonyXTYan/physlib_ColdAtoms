# The distance from an outgoing packet in radial coordinates

Module `PhyslibColdAtoms.Scattering.RadialDistance`, source [`PhyslibColdAtoms/Scattering/RadialDistance.lean`](../../../PhyslibColdAtoms/Scattering/RadialDistance.lean).

## Overview

The error of the momentum state in the frame with free evolution removed can be
computed in position space by restoring that evolution to the outgoing packet.
Each wave is multiplied by the radius before taking the squared difference.
This absorbs the volume factor in three dimensions, so the outer integration is
with respect to the radius alone.

## Key results

* `LongTail.radial_settling_error` gives the integral and its integrability
  for a packet in an arbitrary angular state.
* `shellDistance_sq` and `integrable_shellDistance` specialise the result to
  the shell beam scattered by a unit hard sphere.

## Hypotheses

The nominal amplitude is continuous and supported on a bounded band away from
zero momentum. The central potential is bounded outside a possible core and
has a tail bounded by `D/r⁶`. The kinetic coefficient is positive.

### `PhyslibColdAtoms.Scattering.LongTail.radial_settling_error`

The spatial integral of the squared reduced-wave error gives the squared
momentum error up to the Fourier normalisation.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.radial_settling_error
  {L : PhyslibColdAtoms.Scattering.LongTail} {R D c k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (t : ℝ) :
  have g := MeasureTheory.MemLp.toLp φ ⋯;
  have F := fun r =>
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖↑r *
            (L.wholePacket φ c t (r • ↑n) -
              PhyslibColdAtoms.Scattering.freePacket (L.outMomenta φ) c t (r • ↑n))‖ ^
        2 ∂PhyslibColdAtoms.Scattering.solidAngle;
  MeasureTheory.IntegrableOn F (Set.Ioi 0) MeasureTheory.volume ∧
    ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t g -
            (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) g‖ ^
        2 =
      1 / (2 * Real.pi) ^ 3 * ∫ (r : ℝ) in Set.Ioi 0, F r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`

### `PhyslibColdAtoms.Scattering.integrable_shellDistance`

The angular integral of the squared difference is integrable in the radius.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_shellDistance (t : ℝ) :
  have L :=
    PhyslibColdAtoms.Scattering.LongTail.ofShortRange (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯);
  MeasureTheory.IntegrableOn
    (fun r =>
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖↑r *
              (L.wholePacket PhyslibColdAtoms.Scattering.shellBeam 1 t (r • ↑n) -
                PhyslibColdAtoms.Scattering.freePacket
                  (L.outMomenta PhyslibColdAtoms.Scattering.shellBeam) 1 t (r • ↑n))‖ ^
          2 ∂PhyslibColdAtoms.Scattering.solidAngle)
    (Set.Ioi 0) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.shellDistance_sq`

The exact squared error for the unit hard sphere, including the interior
where the interacting wave vanishes.

```lean
theorem PhyslibColdAtoms.Scattering.shellDistance_sq (t : ℝ) :
  have L :=
    PhyslibColdAtoms.Scattering.LongTail.ofShortRange (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯);
  PhyslibColdAtoms.Scattering.shellDistance t ^ 2 =
    1 / (2 * Real.pi) ^ 3 *
      ∫ (r : ℝ) in Set.Ioi 0,
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖↑r *
                (L.wholePacket PhyslibColdAtoms.Scattering.shellBeam 1 t (r • ↑n) -
                  PhyslibColdAtoms.Scattering.freePacket
                    (L.outMomenta PhyslibColdAtoms.Scattering.shellBeam) 1 t (r • ↑n))‖ ^
            2 ∂PhyslibColdAtoms.Scattering.solidAngle
```
