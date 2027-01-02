# Density of relative states in three dimensions

Module `PhyslibColdAtoms.Scattering.DensityOfStates`, source [`PhyslibColdAtoms/Scattering/DensityOfStates.lean`](../../../PhyslibColdAtoms/Scattering/DensityOfStates.lean).

## Overview

Fix the total momentum of two distinguishable atoms and a single internal channel.
The free relative motion has energy E = ħ²k²/(2μ), where μ is the reduced mass and k
is the length of the wave vector in radians per unit length. In a volume Ω the continuum
prescription counts Ω d³k/(2π)³ states. The angular integral gives 4π and the change
of variable from k to energy gives the density Ωμk/(2π²ħ²). It vanishes at threshold
and grows as the square root of the energy.

## Key results

* `integral_density` and `integrable_density_iff` take a function of energy between
  the three-dimensional wave vector integral and the energy integral.
* `density_kinetic` evaluates the density at a prescribed wave number.
* `states_below` counts the states inside a ball of radius k.

## Hypotheses

The mass and the volume are positive. The continuum measure is an input.
No limit of finite periodic boxes is taken here.

### `PhyslibColdAtoms.Scattering.RelativeStates.waveNumber`

The inverse dispersion on positive energies, extended by zero below threshold.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.waveNumber (μ E : ℝ) : ℝ
```

Definition:

```lean
def waveNumber (μ E : ℝ) : ℝ := √(2 * μ * E) / ℏ
```

### `PhyslibColdAtoms.Scattering.RelativeStates.density`

Density per unit energy for a single channel, counting all directions.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.density (μ Ω E : ℝ) : ℝ
```

Definition:

```lean
def density (μ Ω E : ℝ) : ℝ :=
  Ω * μ * waveNumber μ E / (2 * π ^ 2 * ℏ ^ 2)
```

### `PhyslibColdAtoms.Scattering.RelativeStates.density_eq_zero`

There are no states below threshold and the density vanishes at threshold.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.density_eq_zero {μ E : ℝ} (hμ : 0 < μ) (Ω : ℝ)
  (hE : E ≤ 0) : PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E = 0
```

Hypotheses:

- `hμ : 0 < μ`
- `hE : E ≤ 0`

### `PhyslibColdAtoms.Scattering.RelativeStates.density_pos`

Every positive energy has a strictly positive density.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.density_pos {μ Ω E : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω)
  (hE : 0 < E) : 0 < PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E
```

Hypotheses:

- `hμ : 0 < μ`
- `hΩ : 0 < Ω`
- `hE : 0 < E`

### `PhyslibColdAtoms.Scattering.RelativeStates.continuous_density`

The zero extension is continuous, including at the threshold.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.continuous_density (μ Ω : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω)
```

### `PhyslibColdAtoms.Scattering.RelativeStates.density_eq_sqrt`

The square-root law, including the zero extension on the negative axis.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.density_eq_sqrt {μ : ℝ} (hμ : 0 < μ) (Ω E : ℝ) :
  PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E =
    PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω 1 * √E
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.RelativeStates.waveNumber_kinetic`

The energy determines the length of the wave vector.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.waveNumber_kinetic {μ k : ℝ} (hμ : 0 < μ) (hk : 0 ≤ k) :
  PhyslibColdAtoms.Scattering.RelativeStates.waveNumber μ
      (PhyslibColdAtoms.Bogoliubov.kinetic μ k) =
    k
```

Hypotheses:

- `hμ : 0 < μ`
- `hk : 0 ≤ k`

### `PhyslibColdAtoms.Scattering.RelativeStates.kinetic_waveNumber`

Every non-negative energy belongs to the free dispersion curve.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.kinetic_waveNumber {μ E : ℝ} (hμ : 0 < μ) (hE : 0 ≤ E) :
  PhyslibColdAtoms.Bogoliubov.kinetic μ
      (PhyslibColdAtoms.Scattering.RelativeStates.waveNumber μ E) =
    E
```

Hypotheses:

- `hμ : 0 < μ`
- `hE : 0 ≤ E`

### `PhyslibColdAtoms.Scattering.RelativeStates.density_kinetic`

The density at the energy of an incoming pair, for k ≥ 0.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.density_kinetic {μ k : ℝ} (hμ : 0 < μ) (Ω : ℝ)
  (hk : 0 ≤ k) :
  PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω (PhyslibColdAtoms.Bogoliubov.kinetic μ k) =
    Ω * μ * k / (2 * Real.pi ^ 2 * ↑Constants.ℏ ^ 2)
```

Hypotheses:

- `hμ : 0 < μ`
- `hk : 0 ≤ k`

### `PhyslibColdAtoms.Scattering.RelativeStates.hasDerivAt_kinetic`

The radial Jacobian dE/dk.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.hasDerivAt_kinetic (μ k : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Bogoliubov.kinetic μ) (↑Constants.ℏ ^ 2 * k / μ) k
```

### `PhyslibColdAtoms.Scattering.RelativeStates.kinetic_mono`

Free kinetic energy increases with the positive wave number.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.kinetic_mono {μ : ℝ} (hμ : 0 < μ) :
  MonotoneOn (PhyslibColdAtoms.Bogoliubov.kinetic μ) (Set.Ioi 0)
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.RelativeStates.integral_density`

**Counting states in energy or wave vector gives the same integral.**
The continuum measure has one state per volume (2π)³/Ω in wave vector space.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.integral_density {μ : ℝ} (hμ : 0 < μ) (Ω : ℝ)
  (f : ℝ → ℝ) :
  ∫ (E : ℝ), PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E * f E =
    Ω / (2 * Real.pi) ^ 3 *
      ∫ (K : PhyslibColdAtoms.Scattering.Space3), f (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖)
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.RelativeStates.integrable_density_iff`

**Absolute convergence in the two variables is equivalent.** In particular
the integral formula can be used for unbounded spectral weights.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.integrable_density_iff {μ Ω : ℝ} (hμ : 0 < μ)
  (hΩ : 0 < Ω) (f : ℝ → ℝ) :
  MeasureTheory.Integrable (fun E => PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E * f E)
      MeasureTheory.volume ↔
    MeasureTheory.Integrable (fun K => f (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖))
      MeasureTheory.volume
```

Hypotheses:

- `hμ : 0 < μ`
- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.RelativeStates.states_below`

**The states below ħ²k²/(2μ)** fill a ball of radius k. The count per unit
volume is k³/(6π²), with no spin factor or division by two.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.states_below {μ k : ℝ} (hμ : 0 < μ) (Ω : ℝ)
  (hk : 0 ≤ k) :
  ∫ (E : ℝ) in Set.Iio (PhyslibColdAtoms.Bogoliubov.kinetic μ k),
      PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E =
    Ω * k ^ 3 / (6 * Real.pi ^ 2)
```

Hypotheses:

- `hμ : 0 < μ`
- `hk : 0 ≤ k`
