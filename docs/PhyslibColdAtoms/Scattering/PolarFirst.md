# Polar coordinates, first over the distance

Module `PhyslibColdAtoms.Scattering.PolarFirst`, source [`PhyslibColdAtoms/Scattering/PolarFirst.lean`](../../../PhyslibColdAtoms/Scattering/PolarFirst.lean).

## Overview

`integral_space_eq` integrates over the directions first. To count atoms by their direction the
distance comes first. For a function `F ≥ 0` nothing has to be known about its integral beforehand:
if the integrals along the rays exist and are bounded, `F` is integrable.

## Key results

* `integral_rays` : `∫ F = ∫ dΩ ∫ r² F(rn) dr`, with the integrability.

### `PhyslibColdAtoms.Scattering.integral_rays`

**An integral over space, first over the distance and then over the directions.**

```lean
theorem PhyslibColdAtoms.Scattering.integral_rays {F : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hF0 : ∀ (x : PhyslibColdAtoms.Scattering.Space3), 0 ≤ F x)
  (hm : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume)
  (hi :
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      MeasureTheory.IntegrableOn (fun r => r ^ 2 * F (r • ↑n)) (Set.Ioi 0) MeasureTheory.volume)
  {B : ℝ}
  (hB :
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (r : ℝ) in Set.Ioi 0, r ^ 2 * F (r • ↑n) ≤ B) :
  MeasureTheory.Integrable F MeasureTheory.volume ∧
    MeasureTheory.AEStronglyMeasurable (fun n => ∫ (r : ℝ) in Set.Ioi 0, r ^ 2 * F (r • ↑n))
        PhyslibColdAtoms.Scattering.solidAngle ∧
      ∫ (x : PhyslibColdAtoms.Scattering.Space3), F x =
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ∫ (r : ℝ) in Set.Ioi 0, r ^ 2 * F (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hF0 : ∀ (x : PhyslibColdAtoms.Scattering.Space3), 0 ≤ F x`
- `hm : MeasureTheory.AEStronglyMeasurable F MeasureTheory.volume`
- `hi : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), MeasureTheory.IntegrableOn (fun r => r ^ 2 * F (r • ↑n)) (Set.Ioi 0) MeasureTheory.volume`
- `hB : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ∫ (r : ℝ) in Set.Ioi 0, r ^ 2 * F (r • ↑n) ≤ B`
