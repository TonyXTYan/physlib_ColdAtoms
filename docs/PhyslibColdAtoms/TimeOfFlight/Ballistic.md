# Classical atoms in flight

Module `PhyslibColdAtoms.TimeOfFlight.Ballistic`, source [`PhyslibColdAtoms/TimeOfFlight/Ballistic.lean`](../../../PhyslibColdAtoms/TimeOfFlight/Ballistic.lean).

## Overview

Atoms that do not collide move as `x(t) = X + U t + ½ a t²`, with the position `X` and the velocity `U`
at the release random.

## Key results

* `mean_flight`, `variance_flight`, `variance_flight_of_uncorrelated` : the mean falls as `½ a t²`, and
  `Var x(t) = Var X + 2t Cov(X,U) + t² Var U`, whatever the distribution. `variance_two_times` : two
  pictures give `Var U`, which is `k_BT/m` for a thermal cloud, and the size at the release drops out.
* `velocity_error` : for any average of a function with slope at most `K`, the picture `x(t)/t` gives the
  velocity distribution up to `K E|X|/t`.
* `cloudDensity_eq` : for **any** distribution that depends only on the energy in a harmonic trap, the
  released density only changes its scale, by `√(1 + ωᵢ²t²)` along axis `i`, while it falls. This holds
  for the Maxwell-Boltzmann distribution and for the semiclassical Bose and Fermi gases, where the
  number of atoms per phase space cell is a function of the energy.
* `thermal_density` : a thermal cloud is Gaussian at all times, with
  `σᵢ² = (k_BT/m)(1/ωᵢ² + t²)`; `tendsto_thermal_ratio` : it ends up round.

## A. Any distribution of positions and velocities

### `PhyslibColdAtoms.TimeOfFlight.mean_flight`

The mean position falls freely.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.mean_flight.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X U : Ω → ℝ}
  (hX : MeasureTheory.Integrable X P) (hU : MeasureTheory.Integrable U P) (a t : ℝ) :
  ∫ (s : Ω), X s + t * U s + a * t ^ 2 / 2 ∂P =
    ∫ (s : Ω), X s ∂P + t * ∫ (s : Ω), U s ∂P + a * t ^ 2 / 2
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hX : MeasureTheory.Integrable X P`
- `hU : MeasureTheory.Integrable U P`

### `PhyslibColdAtoms.TimeOfFlight.variance_flight`

**The width of a cloud in flight**: `Var x(t) = Var X + 2t Cov(X,U) + t² Var U`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.variance_flight.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X U : Ω → ℝ}
  (hX : MeasureTheory.MemLp X 2 P) (hU : MeasureTheory.MemLp U 2 P) (a t : ℝ) :
  ProbabilityTheory.variance (fun s => X s + t * U s + a * t ^ 2 / 2) P =
    ProbabilityTheory.variance X P + 2 * t * ProbabilityTheory.covariance X U P +
      t ^ 2 * ProbabilityTheory.variance U P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hX : MeasureTheory.MemLp X 2 P`
- `hU : MeasureTheory.MemLp U 2 P`

### `PhyslibColdAtoms.TimeOfFlight.variance_flight_of_uncorrelated`

Without correlation between position and velocity, `σ(t)² = σ(0)² + σ_v² t²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.variance_flight_of_uncorrelated.{u_1} {Ω : Type u_1}
  [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {X U : Ω → ℝ} (hX : MeasureTheory.MemLp X 2 P) (hU : MeasureTheory.MemLp U 2 P)
  (h0 : ProbabilityTheory.covariance X U P = 0) (a t : ℝ) :
  ProbabilityTheory.variance (fun s => X s + t * U s + a * t ^ 2 / 2) P =
    ProbabilityTheory.variance X P + t ^ 2 * ProbabilityTheory.variance U P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hX : MeasureTheory.MemLp X 2 P`
- `hU : MeasureTheory.MemLp U 2 P`
- `h0 : ProbabilityTheory.covariance X U P = 0`

### `PhyslibColdAtoms.TimeOfFlight.variance_two_times`

**Two pictures give the spread of velocities**, without knowing the size of the source:
`σ(t₂)² - σ(t₁)² = σ_v² (t₂² - t₁²)`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.variance_two_times.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X U : Ω → ℝ}
  (hX : MeasureTheory.MemLp X 2 P) (hU : MeasureTheory.MemLp U 2 P)
  (h0 : ProbabilityTheory.covariance X U P = 0) (a t₁ t₂ : ℝ) :
  ProbabilityTheory.variance (fun s => X s + t₂ * U s + a * t₂ ^ 2 / 2) P -
      ProbabilityTheory.variance (fun s => X s + t₁ * U s + a * t₁ ^ 2 / 2) P =
    (t₂ ^ 2 - t₁ ^ 2) * ProbabilityTheory.variance U P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hX : MeasureTheory.MemLp X 2 P`
- `hU : MeasureTheory.MemLp U 2 P`
- `h0 : ProbabilityTheory.covariance X U P = 0`

### `PhyslibColdAtoms.TimeOfFlight.velocity_error`

**A long flight shows the velocities.** Let `f` have slope at most `K`. Its average over
`x(t)/t = U + X/t` differs from its average over the velocities by at most `K E|X|/t`. This holds in any
number of dimensions and with any correlation between `X` and `U`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.velocity_error.{u_1, u_2} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X U : Ω → E} {f : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
  (hX : MeasureTheory.Integrable X P) (hU : MeasureTheory.AEStronglyMeasurable U P)
  (hfU : MeasureTheory.Integrable (fun s => f (U s)) P) {t : ℝ} (ht : 0 < t) :
  |∫ (s : Ω), f (t⁻¹ • (X s + t • U s)) ∂P - ∫ (s : Ω), f (U s) ∂P| ≤ (↑K * ∫ (s : Ω), ‖X s‖ ∂P) / t
```

Hypotheses:

- `hf : LipschitzWith K f`
- `hX : MeasureTheory.Integrable X P`
- `hU : MeasureTheory.AEStronglyMeasurable U P`
- `hfU : MeasureTheory.Integrable (fun s => f (U s)) P`
- `ht : 0 < t`

## B. A cloud released from a harmonic trap

### `PhyslibColdAtoms.TimeOfFlight.trapEnergy`

The energy of a classical atom in the trap, `½ m ∑ (vᵢ² + ωᵢ² xᵢ²)`.

```lean
def PhyslibColdAtoms.TimeOfFlight.trapEnergy {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (x v : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def trapEnergy (x v : Fin d → ℝ) : ℝ := T.m / 2 * ∑ i, (v i ^ 2 + T.ω i ^ 2 * x i ^ 2)
```

### `PhyslibColdAtoms.TimeOfFlight.cloudDensity`

The density at `x` at time `t` of a cloud that had `F(E)` atoms per volume of phase space `dx dv`
in the trap and then fell freely with the acceleration `a`: an atom that is at `x` with starting velocity
`v` came from `x - v t - ½ a t²`.

```lean
def PhyslibColdAtoms.TimeOfFlight.cloudDensity {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (F : ℝ → ℝ)
  (a x : Fin d → ℝ) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cloudDensity (F : ℝ → ℝ) (a x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ v : Fin d → ℝ, F (trapEnergy T (fun i => x i - v i * t - a i * t ^ 2 / 2) v)
```

### `PhyslibColdAtoms.TimeOfFlight.cloudDensity_eq`

**The released cloud keeps its shape**, for any distribution `F(E)`:
`n(x,t) = n₀(x₁/b₁, …)/(b₁ ⋯ b_d)` with `bᵢ = √(1 + ωᵢ²t²)`, seen from the falling frame.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.cloudDensity_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (F : ℝ → ℝ) (a x : Fin d → ℝ) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.cloudDensity T F a x t =
    (∏ i, PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t)⁻¹ *
      PhyslibColdAtoms.TimeOfFlight.cloudDensity T F 0
        (fun i => (x i - a i * t ^ 2 / 2) / PhyslibColdAtoms.TimeOfFlight.growth (T.ω i) t) 0
```

### `PhyslibColdAtoms.TimeOfFlight.atoms_cloud`

The number of atoms does not change in flight.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.atoms_cloud {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (F : ℝ → ℝ)
  (t : ℝ) :
  ∫ (x : Fin d → ℝ), PhyslibColdAtoms.TimeOfFlight.cloudDensity T F 0 x t =
    ∫ (x : Fin d → ℝ), PhyslibColdAtoms.TimeOfFlight.cloudDensity T F 0 x 0
```

### `PhyslibColdAtoms.TimeOfFlight.width_cloud`

The mean square along axis `i` grows by `1 + ωᵢ²t²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.width_cloud {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (F : ℝ → ℝ)
  (t : ℝ) (i : Fin d) :
  ∫ (x : Fin d → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.cloudDensity T F 0 x t =
    (1 + T.ω i ^ 2 * t ^ 2) *
      ∫ (x : Fin d → ℝ), x i ^ 2 * PhyslibColdAtoms.TimeOfFlight.cloudDensity T F 0 x 0
```

### `PhyslibColdAtoms.TimeOfFlight.thermalWidthSq`

The square of the width of a thermal cloud, `σ² = (k_BT/m)(1/ω² + t²)`.

```lean
def PhyslibColdAtoms.TimeOfFlight.thermalWidthSq (kT m ω t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def thermalWidthSq (kT m ω t : ℝ) : ℝ := kT / m * (1 / ω ^ 2 + t ^ 2)
```

### `PhyslibColdAtoms.TimeOfFlight.thermal_density`

**A thermal cloud in flight**: with the Maxwell-Boltzmann distribution `C e^{-E/k_BT}` the density is
a Gaussian at every time, centred on `½ a t²`, with `σᵢ(t)² = (k_BT/m)(1/ωᵢ² + t²)`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.thermal_density {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) {kT : ℝ}
  (hT : 0 < kT) (C : ℝ) (a x : Fin d → ℝ) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.cloudDensity T (fun E => C * Real.exp (-(E / kT))) a x t =
    PhyslibColdAtoms.TimeOfFlight.cloudDensity T (fun E => C * Real.exp (-(E / kT))) a
        (fun i => a i * t ^ 2 / 2) t *
      Real.exp
        (-∑ i,
            (x i - a i * t ^ 2 / 2) ^ 2 /
              (2 * PhyslibColdAtoms.TimeOfFlight.thermalWidthSq kT T.m (T.ω i) t))
```

Hypotheses:

- `hT : 0 < kT`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_thermal_ratio`

**A thermal cloud ends up round**: the ratio of its widths along two axes tends to one. A condensate
does not (`IsScaling.limit_ratio`).

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_thermal_ratio {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  {kT : ℝ} (hT : 0 < kT) (i j : Fin d) :
  Filter.Tendsto
    (fun t =>
      √(PhyslibColdAtoms.TimeOfFlight.thermalWidthSq kT T.m (T.ω i) t) /
        √(PhyslibColdAtoms.TimeOfFlight.thermalWidthSq kT T.m (T.ω j) t))
    Filter.atTop (nhds 1)
```

Hypotheses:

- `hT : 0 < kT`
