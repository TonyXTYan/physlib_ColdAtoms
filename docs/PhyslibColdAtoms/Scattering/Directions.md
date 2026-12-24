# How the atoms spread over the halo

Module `PhyslibColdAtoms.Scattering.Directions`, source [`PhyslibColdAtoms/Scattering/Directions.lean`](../../../PhyslibColdAtoms/Scattering/Directions.lean).

## Overview

The conservation laws put the atoms on a sphere, the scattering amplitude `f(n)` says where on it:
the chance to leave in a small solid angle `dΩ` around `n` is `|f(n)|² dΩ/σ`. For pure s-wave
scattering `f` is one number, so the halo is filled evenly.

## Key results

* `solidAngle`, `solidAngle_univ` : the measure `dΩ` on the sphere, with total `4π`.
* `measurePreserving_turn`, `integral_turn` : it does not change under rotations and reflections.
* `integral_inner`, `integral_inner_mul_inner` : `∫ n·e dΩ = 0` and
  `∫ (n·e)(n·e') dΩ = (4π/3) e·e'`.
* `scattered_flux` : the wave `f e^{ikr}/r` carries `|f|² ħk/m_r` through every unit of solid
  angle, that is `|f|²` times the flux of the incoming wave.
* `haloMean` : the mean over the halo of a quantity that depends on the direction;
  `haloMean_sWave`, `haloFraction_sWave` : **for s-wave scattering it is the uniform mean over the
  sphere**, whatever the potential.
* `mean_velocity`, `mean_velocity_mul`, `mean_velocity_cross` : mean velocity `V`; the same spread
  `r²/3` along every axis; and the full anticorrelation `-r₁r₂/3` between the two atoms along the
  same axis, none between different axes.

## A. Solid angle

### `PhyslibColdAtoms.Scattering.Direction`

A direction in space: a unit vector.

```lean
abbrev PhyslibColdAtoms.Scattering.Direction : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable abbrev Direction := sphere (0 : Space3) 1
```

### `PhyslibColdAtoms.Scattering.solidAngle`

The solid angle `dΩ`.

```lean
def PhyslibColdAtoms.Scattering.solidAngle :
  MeasureTheory.Measure ↑PhyslibColdAtoms.Scattering.Direction
```

Definition:

```lean
noncomputable def solidAngle : Measure Direction := (volume : Measure Space3).toSphere
```

### `PhyslibColdAtoms.Scattering.instIsFiniteMeasureElemSpace3DirectionSolidAngle`

```lean
instance PhyslibColdAtoms.Scattering.instIsFiniteMeasureElemSpace3DirectionSolidAngle :
  MeasureTheory.IsFiniteMeasure PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.solidAngle_univ`

All directions together: `4π`.

```lean
theorem PhyslibColdAtoms.Scattering.solidAngle_univ :
  PhyslibColdAtoms.Scattering.solidAngle.real Set.univ = 4 * Real.pi
```

### `PhyslibColdAtoms.Scattering.integrable_direction`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_direction.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  {g : ↑PhyslibColdAtoms.Scattering.Direction → F} (hg : Continuous g) :
  MeasureTheory.Integrable g PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.turn`

A rotation or reflection of space, acting on directions.

```lean
def PhyslibColdAtoms.Scattering.turn
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ↑PhyslibColdAtoms.Scattering.Direction
```

Definition:

```lean
noncomputable def turn (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : Direction) : Direction :=
  ⟨L n, by simp⟩
```

### `PhyslibColdAtoms.Scattering.coe_turn`

```lean
theorem PhyslibColdAtoms.Scattering.coe_turn
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ↑(PhyslibColdAtoms.Scattering.turn L n) = L ↑n
```

### `PhyslibColdAtoms.Scattering.continuous_turn`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_turn
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) :
  Continuous (PhyslibColdAtoms.Scattering.turn L)
```

### `PhyslibColdAtoms.Scattering.turn_injective`

```lean
theorem PhyslibColdAtoms.Scattering.turn_injective
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) :
  Function.Injective (PhyslibColdAtoms.Scattering.turn L)
```

### `PhyslibColdAtoms.Scattering.turn_symm`

```lean
theorem PhyslibColdAtoms.Scattering.turn_symm
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.turn L (PhyslibColdAtoms.Scattering.turn L.symm n) = n
```

### `PhyslibColdAtoms.Scattering.measurePreserving_turn`

**The solid angle does not change under rotations and reflections.**

```lean
theorem PhyslibColdAtoms.Scattering.measurePreserving_turn
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.MeasurePreserving (PhyslibColdAtoms.Scattering.turn L)
    PhyslibColdAtoms.Scattering.solidAngle PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.integral_turn`

Integrals over all directions do not change under rotations and reflections.

```lean
theorem PhyslibColdAtoms.Scattering.integral_turn.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (g : ↑PhyslibColdAtoms.Scattering.Direction → F) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      g (PhyslibColdAtoms.Scattering.turn L n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), g n ∂PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.integral_neg_direction`

The same for the opposite direction.

```lean
theorem PhyslibColdAtoms.Scattering.integral_neg_direction.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (g : ↑PhyslibColdAtoms.Scattering.Direction → F) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), g (-n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), g n ∂PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.continuous_inner_direction`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_inner_direction (e : PhyslibColdAtoms.Scattering.Space3) :
  Continuous fun n => inner ℝ (↑n) e
```

### `PhyslibColdAtoms.Scattering.integrable_inner_sq`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_inner_sq (e : PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.Integrable (fun n => inner ℝ (↑n) e ^ 2) PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.integral_of_odd`

A quantity that changes sign with the direction has the mean zero.

```lean
theorem PhyslibColdAtoms.Scattering.integral_of_odd.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {g : ↑PhyslibColdAtoms.Scattering.Direction → F}
  (hg : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), g (-n) = -g n) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), g n ∂PhyslibColdAtoms.Scattering.solidAngle = 0
```

Hypotheses:

- `hg : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), g (-n) = -g n`

### `PhyslibColdAtoms.Scattering.integral_inner`

`∫ n·e dΩ = 0`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_inner (e : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      inner ℝ (↑n) e ∂PhyslibColdAtoms.Scattering.solidAngle =
    0
```

### `PhyslibColdAtoms.Scattering.integral_inner_sq`

`∫ (n·e)² dΩ = (4π/3)|e|²`: every axis has the same share.

```lean
theorem PhyslibColdAtoms.Scattering.integral_inner_sq (e : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      inner ℝ (↑n) e ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi / 3 * ‖e‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.integral_inner_mul_inner`

**Different axes are uncorrelated**: `∫ (n·e)(n·e') dΩ = (4π/3) e·e'`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_inner_mul_inner (e e' : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      inner ℝ (↑n) e * inner ℝ (↑n) e' ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi / 3 * inner ℝ e e'
```

## B. From the amplitude to the number of atoms

### `PhyslibColdAtoms.Scattering.scattered_flux`

**Flux of the scattered wave**: `(ħ/m_r) Im(ψ* ∂ᵣψ)` of `ψ = f e^{ikr}/r` is
`(ħk/m_r)|f|²/r²`. Through the area `r²dΩ` this is `|f|²dΩ` times the flux `ħk/m_r` of an incoming
wave of size one, at every distance.

```lean
theorem PhyslibColdAtoms.Scattering.scattered_flux (ħ μ k : ℝ) (f : ℂ) {r : ℝ} (hr : r ≠ 0) :
  ∃ d,
    HasDerivAt (fun r => f * Complex.exp (Complex.I * ↑(k * r)) / ↑r) d r ∧
      ħ / μ * ((starRingEnd ℂ) (f * Complex.exp (Complex.I * ↑(k * r)) / ↑r) * d).im =
        ħ * k / μ * (‖f‖ ^ 2 / r ^ 2)
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibColdAtoms.Scattering.totalCrossSection`

The total cross-section `∫ |f(n)|² dΩ` of two distinguishable atoms.

```lean
def PhyslibColdAtoms.Scattering.totalCrossSection (f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ) : ℝ
```

Definition:

```lean
noncomputable def totalCrossSection (f : Direction → ℂ) : ℝ := ∫ n, ‖f n‖ ^ 2 ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.totalCrossSection_const`

For an amplitude that is one number, `σ = 4π|f|²`.

```lean
theorem PhyslibColdAtoms.Scattering.totalCrossSection_const (c : ℂ) :
  (PhyslibColdAtoms.Scattering.totalCrossSection fun x => c) = 4 * Real.pi * ‖c‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.haloMean`

The mean over the halo, `∫ g(n)|f(n)|² dΩ / σ`, of a quantity `g` that depends on the direction
`n` of the relative velocity.

```lean
def PhyslibColdAtoms.Scattering.haloMean.{u_1} {F : Type u_1} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ)
  (g : ↑PhyslibColdAtoms.Scattering.Direction → F) : F
```

Definition:

```lean
noncomputable def haloMean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Direction → ℂ)
    (g : Direction → F) : F := (totalCrossSection f)⁻¹ • ∫ n, ‖f n‖ ^ 2 • g n ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.haloMean_sWave`

**S-wave scattering fills the halo evenly**: the mean over the halo is the mean over the sphere,
whatever the potential, the energy and the masses.

```lean
theorem PhyslibColdAtoms.Scattering.haloMean_sWave.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {c : ℂ} (hc : c ≠ 0) (g : ↑PhyslibColdAtoms.Scattering.Direction → F) :
  PhyslibColdAtoms.Scattering.haloMean (fun x => c) g =
    (4 * Real.pi)⁻¹ •
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), g n ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.haloFraction_sWave`

The share of the atoms in a set `A` of directions is its share of the solid angle.

```lean
theorem PhyslibColdAtoms.Scattering.haloFraction_sWave {c : ℂ} (hc : c ≠ 0)
  {A : Set ↑PhyslibColdAtoms.Scattering.Direction} (hA : MeasurableSet A) :
  PhyslibColdAtoms.Scattering.haloMean (fun x => c) (A.indicator fun x => 1) =
    PhyslibColdAtoms.Scattering.solidAngle.real A / (4 * Real.pi)
```

Hypotheses:

- `hc : c ≠ 0`
- `hA : MeasurableSet A`

### `PhyslibColdAtoms.Scattering.haloMean_turn`

It has no preferred direction: turning the halo changes nothing.

```lean
theorem PhyslibColdAtoms.Scattering.haloMean_turn.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {c : ℂ} (hc : c ≠ 0)
  (L : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (g : ↑PhyslibColdAtoms.Scattering.Direction → F) :
  (PhyslibColdAtoms.Scattering.haloMean (fun x => c) fun n =>
      g (PhyslibColdAtoms.Scattering.turn L n)) =
    PhyslibColdAtoms.Scattering.haloMean (fun x => c) g
```

Hypotheses:

- `hc : c ≠ 0`

## C. Velocities in an s-wave halo

### `PhyslibColdAtoms.Scattering.haloVelocity`

Velocities of the two atoms when the relative velocity points along `n`; by
`isElastic_iff_direction` these are all the elastic collisions.

```lean
def PhyslibColdAtoms.Scattering.haloVelocity (m₁ m₂ : ℝ) (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def haloVelocity (n : Direction) : Space3 × Space3 :=
  (centre m₁ m₂ v₁ v₂ + haloRadius m₁ m₂ v₁ v₂ • (n : Space3),
    centre m₁ m₂ v₁ v₂ - haloRadius m₂ m₁ v₂ v₁ • (n : Space3))
```

### `PhyslibColdAtoms.Scattering.isElastic_haloVelocity`

```lean
theorem PhyslibColdAtoms.Scattering.isElastic_haloVelocity {m₁ m₂ : ℝ}
  {v₁ v₂ : PhyslibColdAtoms.Scattering.Space3} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hv : v₁ ≠ v₂)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂
    (PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).1
    (PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).2
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hv : v₁ ≠ v₂`

### `PhyslibColdAtoms.Scattering.mean_velocity`

The mean velocity of either species in an s-wave halo is that of the centre of mass.

```lean
theorem PhyslibColdAtoms.Scattering.mean_velocity (m₁ m₂ : ℝ) (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3)
  {c : ℂ} (hc : c ≠ 0) (e : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.haloMean (fun x => c) fun n =>
        inner ℝ (PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).1 e) =
      inner ℝ (PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂) e ∧
    (PhyslibColdAtoms.Scattering.haloMean (fun x => c) fun n =>
        inner ℝ (PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).2 e) =
      inner ℝ (PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂) e
```

Hypotheses:

- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.mean_velocity_mul`

**The same spread along every axis**: seen from the centre of mass, components of the velocity
of species one have the mean product `(r₁²/3) e·e'`.

```lean
theorem PhyslibColdAtoms.Scattering.mean_velocity_mul (m₁ m₂ : ℝ)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℂ} (hc : c ≠ 0)
  (e e' : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.haloMean (fun x => c) fun n =>
      inner ℝ
          ((PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).1 -
            PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
          e *
        inner ℝ
          ((PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).1 -
            PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
          e') =
    PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ ^ 2 / 3 * inner ℝ e e'
```

Hypotheses:

- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.mean_velocity_cross`

**The two atoms are fully anticorrelated along the same axis**, and not at all along different
ones: the mean product of a component of atom one and one of atom two is `-(r₁r₂/3) e·e'`.

```lean
theorem PhyslibColdAtoms.Scattering.mean_velocity_cross (m₁ m₂ : ℝ)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℂ} (hc : c ≠ 0)
  (e e' : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.haloMean (fun x => c) fun n =>
      inner ℝ
          ((PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).1 -
            PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
          e *
        inner ℝ
          ((PhyslibColdAtoms.Scattering.haloVelocity m₁ m₂ v₁ v₂ n).2 -
            PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
          e') =
    -(PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ *
            PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁ /
          3 *
        inner ℝ e e')
```

Hypotheses:

- `hc : c ≠ 0`
