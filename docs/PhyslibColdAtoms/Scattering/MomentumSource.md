# An explicit three-dimensional source for the Bragg test

Module `PhyslibColdAtoms.Scattering.MomentumSource`, source [`PhyslibColdAtoms/Scattering/MomentumSource.lean`](../../../PhyslibColdAtoms/Scattering/MomentumSource.lean).

## Overview

Take the uniform law on the entire allowed box of half total momenta.
It is symmetric about zero, and every nonzero linear projection of the
total momentum has strictly positive variance. The kick direction has a
particularly narrow tolerance because free phases vary rapidly at long
flight times.

## Key results

* `boxSource_small` gives the required support property almost surely.
* `boxSource_mean` and `boxSource_variance` describe the actual total
  momentum, twice the random half momentum.
* `boxSource_bell` instantiates the all-pair theorem for this continuous
  source and a concrete common shell and calibrated pulse family.

## Hypotheses

Classical mixing over the centre-of-mass motion, independent of the
settings, with the same relative shell in all sectors. The arms are
distinguishable, the masses and sphere radius are one and ℏ = 1.
There is no lower bound on a laboratory production rate.

### `PhyslibColdAtoms.Scattering.boostBox`

The box for s = P/2 permits |P₀−P₁| ≤ 4 × 10⁻¹⁴ and
|P₁|, |P₂| ≤ 2 × 10⁻⁵.

```lean
def PhyslibColdAtoms.Scattering.boostBox : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def boostBox : Set Space3 := {s | SmallBoost s}
```

### `PhyslibColdAtoms.Scattering.boxSource`

Uniform half total momentum throughout the sheared three-dimensional box.

```lean
def PhyslibColdAtoms.Scattering.boxSource : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def boxSource : Measure Space3 := (volume boostBox)⁻¹ • volume.restrict boostBox
```

### `PhyslibColdAtoms.Scattering.instIsProbabilityMeasureSpace3BoxSource`

Restriction to the box and division by its positive, finite volume give unit mass.

```lean
instance PhyslibColdAtoms.Scattering.instIsProbabilityMeasureSpace3BoxSource :
  MeasureTheory.IsProbabilityMeasure PhyslibColdAtoms.Scattering.boxSource
```

### `PhyslibColdAtoms.Scattering.boxSource_small`

Every sector outside the prescribed tolerances has probability zero.

```lean
theorem PhyslibColdAtoms.Scattering.boxSource_small :
  ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂PhyslibColdAtoms.Scattering.boxSource,
    PhyslibColdAtoms.Scattering.SmallBoost s
```

### `PhyslibColdAtoms.Scattering.totalComponent`

A projection of the actual total momentum P = 2s along a fixed vector.

```lean
def PhyslibColdAtoms.Scattering.totalComponent (v s : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def totalComponent (v s : Space3) : ℝ := ⟪v, (2 : ℝ) • s⟫
```

### `PhyslibColdAtoms.Scattering.boxSource_mean`

The total momentum has mean zero in every direction.

```lean
theorem PhyslibColdAtoms.Scattering.boxSource_mean (v : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (s : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.totalComponent v s ∂PhyslibColdAtoms.Scattering.boxSource =
    0
```

### `PhyslibColdAtoms.Scattering.boxSource_variance`

This is a genuine three-dimensional spread. No nonzero direction,
including that of the kick, has a deterministic total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.boxSource_variance {v : PhyslibColdAtoms.Scattering.Space3}
  (hv : v ≠ 0) :
  0 <
    ProbabilityTheory.variance (PhyslibColdAtoms.Scattering.totalComponent v)
      PhyslibColdAtoms.Scattering.boxSource
```

Hypotheses:

- `hv : v ≠ 0`

### `PhyslibColdAtoms.Scattering.boxSource_bell`

The exact relative shell, nominal pulses and the continuous box
law satisfy the all-pair guarantee at time 10⁹.

```lean
theorem PhyslibColdAtoms.Scattering.boxSource_bell :
  2 + 85 / 10 ^ 13 <
    PhyslibColdAtoms.Scattering.KickSelection.strips.mixedCHSH
      (PhyslibColdAtoms.Scattering.sphereMeasurement 1000000000
        PhyslibColdAtoms.Scattering.shellInput)
      PhyslibColdAtoms.Scattering.boxSource (PhyslibColdAtoms.Scattering.KickSetting.nominal 0)
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (Real.pi / 2))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (3 * Real.pi / 4))
      (PhyslibColdAtoms.Scattering.KickSetting.nominal (5 * Real.pi / 4))
```
