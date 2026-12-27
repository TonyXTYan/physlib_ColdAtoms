# An explicit three-dimensional source for the Bragg test

Module `PhyslibColdAtoms.Scattering.MomentumSource`, source [`PhyslibColdAtoms/Scattering/MomentumSource.lean`](../../../PhyslibColdAtoms/Scattering/MomentumSource.lean).

## Overview

Take the uniform law on the entire allowed box of half total momenta.
It is symmetric about zero, and every nonzero linear projection of the
total momentum has strictly positive variance. The kick direction has a
particularly narrow tolerance because free phases vary rapidly at long
flight times.

## Key results

* `uniformBox_variance` allows any positive shear bound up to 10⁻⁵.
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

### `PhyslibColdAtoms.Scattering.momentumBox`

A centred sheared box of half total momenta with shear bound b.

```lean
def PhyslibColdAtoms.Scattering.momentumBox (b : ℝ) : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def momentumBox (b : ℝ) : Set Space3 := kickCell (-(1 / 4)) b (1 / 10 ^ 5)
```

### `PhyslibColdAtoms.Scattering.mem_momentumBox`

Half total momenta in the box satisfy three independent bounds
in the sheared frame.

```lean
theorem PhyslibColdAtoms.Scattering.mem_momentumBox {s : PhyslibColdAtoms.Scattering.Space3} {b : ℝ} :
  s ∈ PhyslibColdAtoms.Scattering.momentumBox b ↔
    |s.ofLp 0 - s.ofLp 1| ≤ b ∧ |s.ofLp 1| ≤ 1 / 10 ^ 5 ∧ |s.ofLp 2| ≤ 1 / 10 ^ 5
```

### `PhyslibColdAtoms.Scattering.momentumBox_volume`

The volume of the box scales linearly with its shear bound.

```lean
theorem PhyslibColdAtoms.Scattering.momentumBox_volume {b : ℝ} (hb : 0 ≤ b) :
  MeasureTheory.volume.real (PhyslibColdAtoms.Scattering.momentumBox b) = 8 * b / 10 ^ 10
```

Hypotheses:

- `hb : 0 ≤ b`

### `PhyslibColdAtoms.Scattering.uniformBox`

Uniform law on the sheared box of half total momenta for b positive.

```lean
def PhyslibColdAtoms.Scattering.uniformBox (b : ℝ) :
  MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def uniformBox (b : ℝ) : Measure Space3 :=
  (volume (momentumBox b))⁻¹ • volume.restrict (momentumBox b)
```

### `PhyslibColdAtoms.Scattering.uniformBox_probability`

Positive shear gives a nonzero, finite normalising constant.

```lean
theorem PhyslibColdAtoms.Scattering.uniformBox_probability {b : ℝ} (hb : 0 < b) :
  MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.Scattering.uniformBox b)
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.uniformBox_mem`

The uniform law is supported on the stated box.

```lean
theorem PhyslibColdAtoms.Scattering.uniformBox_mem (b : ℝ) :
  ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂PhyslibColdAtoms.Scattering.uniformBox b,
    s ∈ PhyslibColdAtoms.Scattering.momentumBox b
```

### `PhyslibColdAtoms.Scattering.uniformBox_inner`

The probability of a narrower centred box is exactly the ratio
of the shear bounds. The two transverse tolerances stay fixed.

```lean
theorem PhyslibColdAtoms.Scattering.uniformBox_inner {b c : ℝ} (hc : 0 ≤ c) (h : c ≤ b) :
  (PhyslibColdAtoms.Scattering.uniformBox b).real (PhyslibColdAtoms.Scattering.momentumBox c) =
    c / b
```

Hypotheses:

- `hc : 0 ≤ c`
- `h : c ≤ b`

### `PhyslibColdAtoms.Scattering.totalComponent`

A projection of the actual total momentum P = 2s along a fixed vector.

```lean
def PhyslibColdAtoms.Scattering.totalComponent (v s : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def totalComponent (v s : Space3) : ℝ := ⟪v, (2 : ℝ) • s⟫
```

### `PhyslibColdAtoms.Scattering.uniformBox_mean`

Reflection symmetry gives zero mean total momentum in every direction.

```lean
theorem PhyslibColdAtoms.Scattering.uniformBox_mean (b : ℝ) (v : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (s : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.totalComponent v s ∂PhyslibColdAtoms.Scattering.uniformBox b =
    0
```

### `PhyslibColdAtoms.Scattering.uniformBox_variance`

For every positive shear bound up to 10⁻⁵ each nonzero linear
projection of the actual total momentum has positive variance.

```lean
theorem PhyslibColdAtoms.Scattering.uniformBox_variance {b : ℝ} (hb : 0 < b) (hu : b ≤ 1 / 10 ^ 5)
  {v : PhyslibColdAtoms.Scattering.Space3} (hv : v ≠ 0) :
  0 <
    ProbabilityTheory.variance (PhyslibColdAtoms.Scattering.totalComponent v)
      (PhyslibColdAtoms.Scattering.uniformBox b)
```

Hypotheses:

- `hb : 0 < b`
- `hu : b ≤ 1 / 10 ^ 5`
- `hv : v ≠ 0`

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

### `PhyslibColdAtoms.Scattering.boostBox_eq`

The original source uses the fixed shear allowance for the 901 strips.

```lean
theorem PhyslibColdAtoms.Scattering.boostBox_eq :
  PhyslibColdAtoms.Scattering.boostBox = PhyslibColdAtoms.Scattering.momentumBox (2 / 10 ^ 14)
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
