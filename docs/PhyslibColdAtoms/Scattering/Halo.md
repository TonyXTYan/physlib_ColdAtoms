# The collision halo of two species

Module `PhyslibColdAtoms.Scattering.Halo`, source [`PhyslibColdAtoms/Scattering/Halo.lean`](../../../PhyslibColdAtoms/Scattering/Halo.lean).

## Overview

Two atoms with masses `m₁`, `m₂` and velocities `v₁`, `v₂` collide elastically. Momentum and energy
conservation leave only the direction of the relative velocity free. So the atoms of each species
come out on a sphere around the velocity `V` of the centre of mass: the collision halo.

For unequal masses the two spheres have the same centre and different radii, `m₂/M · |v₁ - v₂|` for
species one and `m₁/M · |v₁ - v₂|` for species two: the lighter species is on the larger sphere. In
momentum, seen from the centre of mass, they are the same sphere of radius `m_r|v₁ - v₂|`.

## Key results

* `isElastic_iff`, `isElastic_iff_direction` : what the conservation laws leave free.
* `IsElastic.norm_sub_centre_left`, `IsElastic.norm_sub_centre_right` : **the radii**;
  `mass_mul_haloRadius`, `haloRadius_add` : their ratio is `m₂/m₁` and their sum `|v₁ - v₂|`.
* `norm_sub_centre_init` : the clouds that collide sit on the spheres too.
* `IsElastic.back_to_back` : **the two atoms fly apart in opposite directions** in the
  centre-of-mass frame, with momenta that cancel.
* `IsElastic.inner_eq_zero` : equal masses, one at rest: the atoms leave at a right angle.
* `norm_flight_sub`, `centre_flight` : **after a time `t`** of flight, with or without gravity, the
  spheres have the same centre and the radii `t` times those in velocity; a pair that started
  a distance `s` from the middle is off the sphere by at most `s`.
* `abs_norm_sub_centre_mean_le` : clouds with a spread of velocities give a shell with a width, at
  most `δ₁ + 2(m₂/M)δ₂` to either side for species one.
* `IsElastic.back_to_back_spread` : the back-to-back correlation is blurred only by the spread of
  the total momentum.

## A. What the conservation laws leave free

### `PhyslibColdAtoms.Scattering.IsElastic`

An elastic collision of atoms with masses `m₁`, `m₂` that takes the velocities `v₁`, `v₂` to
`w₁`, `w₂`.

```lean
structure PhyslibColdAtoms.Scattering.IsElastic.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (m₁ m₂ : ℝ) (v₁ v₂ w₁ w₂ : E) : Prop
```

Definition:

```lean
structure IsElastic (m₁ m₂ : ℝ) (v₁ v₂ w₁ w₂ : E) : Prop where
  momentum : m₁ • w₁ + m₂ • w₂ = m₁ • v₁ + m₂ • v₂
  energy : m₁ / 2 * ‖w₁‖ ^ 2 + m₂ / 2 * ‖w₂‖ ^ 2 = m₁ / 2 * ‖v₁‖ ^ 2 + m₂ / 2 * ‖v₂‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.centre_eq_smul`

```lean
theorem PhyslibColdAtoms.Scattering.centre_eq_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (m₁ m₂ : ℝ) (v₁ v₂ : E) :
  PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂ = (m₁ + m₂)⁻¹ • (m₁ • v₁ + m₂ • v₂)
```

### `PhyslibColdAtoms.Scattering.isElastic_iff`

**Conservation of momentum and energy** says: the centre of mass keeps its velocity and the
relative velocity keeps its length.

```lean
theorem PhyslibColdAtoms.Scattering.isElastic_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E} :
  PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂ ↔
    PhyslibColdAtoms.Scattering.centre m₁ m₂ w₁ w₂ =
        PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂ ∧
      ‖w₁ - w₂‖ = ‖v₁ - v₂‖
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Scattering.isElastic_iff_direction`

**Every direction is allowed, and nothing else is free**: after an elastic collision
`w₁ = V + (m₂/M)|v₁ - v₂| n` and `w₂ = V - (m₁/M)|v₁ - v₂| n` for a unit vector `n`, and every unit
vector gives an elastic collision.

```lean
theorem PhyslibColdAtoms.Scattering.isElastic_iff_direction.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E} (hv : v₁ ≠ v₂) :
  PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂ ↔
    ∃ n,
      ‖n‖ = 1 ∧
        w₁ = PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂ + (m₂ / (m₁ + m₂) * ‖v₁ - v₂‖) • n ∧
          w₂ = PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂ - (m₁ / (m₁ + m₂) * ‖v₁ - v₂‖) • n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hv : v₁ ≠ v₂`

## B. The radii

### `PhyslibColdAtoms.Scattering.haloRadius`

Radius, in velocity, of the halo of the species with mass `m₁` after a collision with the
species of mass `m₂`: `m₂/M · |v₁ - v₂|`.

```lean
def PhyslibColdAtoms.Scattering.haloRadius.{u_1} {E : Type u_1} [NormedAddCommGroup E] (m₁ m₂ : ℝ)
  (v₁ v₂ : E) : ℝ
```

Definition:

```lean
noncomputable def haloRadius (m₁ m₂ : ℝ) (v₁ v₂ : E) : ℝ := m₂ / (m₁ + m₂) * ‖v₁ - v₂‖
```

### `PhyslibColdAtoms.Scattering.mass_mul_haloRadius`

`m₁r₁ = m₂r₂ = m_r|v₁ - v₂|`: in momentum the two spheres are the same.

```lean
theorem PhyslibColdAtoms.Scattering.mass_mul_haloRadius.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  (m₁ m₂ : ℝ) (v₁ v₂ : E) :
  m₁ * PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ =
      PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ * ‖v₁ - v₂‖ ∧
    m₂ * PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁ =
      PhyslibColdAtoms.Scattering.reducedMass m₁ m₂ * ‖v₁ - v₂‖
```

### `PhyslibColdAtoms.Scattering.haloRadius_add`

The two radii add up to the relative speed.

```lean
theorem PhyslibColdAtoms.Scattering.haloRadius_add.{u_1} {E : Type u_1} [NormedAddCommGroup E] {m₁ m₂ : ℝ}
  (hM : m₁ + m₂ ≠ 0) (v₁ v₂ : E) :
  PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ +
      PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁ =
    ‖v₁ - v₂‖
```

Hypotheses:

- `hM : m₁ + m₂ ≠ 0`

### `PhyslibColdAtoms.Scattering.haloRadius_lt_iff`

**The lighter species is on the larger sphere.**

```lean
theorem PhyslibColdAtoms.Scattering.haloRadius_lt_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ : E} (hv : v₁ ≠ v₂) :
  PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁ <
      PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ ↔
    m₁ < m₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hv : v₁ ≠ v₂`

### `PhyslibColdAtoms.Scattering.haloRadius_self`

For equal masses both radii are half of the relative speed: one sphere for both atoms.

```lean
theorem PhyslibColdAtoms.Scattering.haloRadius_self.{u_1} {E : Type u_1} [NormedAddCommGroup E] {m : ℝ}
  (hm : m ≠ 0) (v₁ v₂ : E) : PhyslibColdAtoms.Scattering.haloRadius m m v₁ v₂ = ‖v₁ - v₂‖ / 2
```

Hypotheses:

- `hm : m ≠ 0`

### `PhyslibColdAtoms.Scattering.norm_sub_centre_init`

The clouds before the collision sit on the two spheres, at opposite ends.

```lean
theorem PhyslibColdAtoms.Scattering.norm_sub_centre_init.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v₁ v₂ : E) :
  ‖v₁ - PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂‖ =
      PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ ∧
    ‖v₂ - PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂‖ =
      PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Scattering.IsElastic.norm_sub_centre_left`

**The halo of species one**: a sphere around the centre-of-mass velocity with the radius
`m₂/M · |v₁ - v₂|`.

```lean
theorem PhyslibColdAtoms.Scattering.IsElastic.norm_sub_centre_left.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  {v₁ v₂ w₁ w₂ : E} (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) :
  ‖w₁ - PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂‖ =
    PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`

### `PhyslibColdAtoms.Scattering.IsElastic.norm_sub_centre_right`

**The halo of species two**: the same centre, and the radius `m₁/M · |v₁ - v₂|`.

```lean
theorem PhyslibColdAtoms.Scattering.IsElastic.norm_sub_centre_right.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  {v₁ v₂ w₁ w₂ : E} (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) :
  ‖w₂ - PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂‖ =
    PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`

### `PhyslibColdAtoms.Scattering.IsElastic.back_to_back`

**Back to back**: seen from the centre of mass the momenta of the two atoms cancel, so each atom
tells where its partner is.

```lean
theorem PhyslibColdAtoms.Scattering.IsElastic.back_to_back.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E}
  (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) :
  m₂ • (w₂ - PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂) =
    -(m₁ • (w₁ - PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`

### `PhyslibColdAtoms.Scattering.IsElastic.inner_eq_zero`

**Equal masses, one atom at rest**: the two atoms leave at a right angle.

```lean
theorem PhyslibColdAtoms.Scattering.IsElastic.inner_eq_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m : ℝ} (hm : 0 < m) {v w₁ w₂ : E}
  (h : PhyslibColdAtoms.Scattering.IsElastic m m v 0 w₁ w₂) : inner ℝ w₁ w₂ = 0
```

Hypotheses:

- `hm : 0 < m`
- `h : PhyslibColdAtoms.Scattering.IsElastic m m v 0 w₁ w₂`

## C. Free flight

### `PhyslibColdAtoms.Scattering.flight`

Position after a time `t` in a uniform gravitational field `g`, from `x₀` with velocity `w`.

```lean
def PhyslibColdAtoms.Scattering.flight.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (g x₀ w : E) (t : ℝ) : E
```

Definition:

```lean
noncomputable def flight (g x₀ w : E) (t : ℝ) : E := x₀ + t • w + (t ^ 2 / 2) • g
```

### `PhyslibColdAtoms.Scattering.flight_sub`

Distances after the flight: gravity drops out, `s` is the distance of the starting points.

```lean
theorem PhyslibColdAtoms.Scattering.flight_sub.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (g x₀ s w V : E) (t : ℝ) :
  PhyslibColdAtoms.Scattering.flight g (x₀ + s) w t - PhyslibColdAtoms.Scattering.flight g x₀ V t =
    t • (w - V) + s
```

### `PhyslibColdAtoms.Scattering.centre_flight`

The centre of mass of the pair flies like one atom.

```lean
theorem PhyslibColdAtoms.Scattering.centre_flight.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (g x₁ x₂ w₁ w₂ : E) (t : ℝ) :
  PhyslibColdAtoms.Scattering.centre m₁ m₂ (PhyslibColdAtoms.Scattering.flight g x₁ w₁ t)
      (PhyslibColdAtoms.Scattering.flight g x₂ w₂ t) =
    PhyslibColdAtoms.Scattering.flight g (PhyslibColdAtoms.Scattering.centre m₁ m₂ x₁ x₂)
      (PhyslibColdAtoms.Scattering.centre m₁ m₂ w₁ w₂) t
```

Hypotheses:

- `hM : m₁ + m₂ ≠ 0`

### `PhyslibColdAtoms.Scattering.norm_flight_sub`

**The halo in space.** For a pair that starts at `x₀`, after a time `t ≥ 0` each atom is on a
sphere around the point that flies with the velocity of the centre of mass, whatever the uniform
gravity. The two spheres have the same centre at all times, and radii in the ratio `m₂ : m₁`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_flight_sub.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E}
  (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) (g x₀ : E) {t : ℝ} (ht : 0 ≤ t) :
  ‖PhyslibColdAtoms.Scattering.flight g x₀ w₁ t -
          PhyslibColdAtoms.Scattering.flight g x₀ (PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
            t‖ =
      t * PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂ ∧
    ‖PhyslibColdAtoms.Scattering.flight g x₀ w₂ t -
          PhyslibColdAtoms.Scattering.flight g x₀ (PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
            t‖ =
      t * PhyslibColdAtoms.Scattering.haloRadius m₂ m₁ v₂ v₁
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.abs_norm_flight_sub_le`

An atom that starts at a distance from the middle of the clouds misses the sphere by at most
that distance, however long it flies.

```lean
theorem PhyslibColdAtoms.Scattering.abs_norm_flight_sub_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ : E}
  (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) (g x₀ s : E) {t : ℝ} (ht : 0 ≤ t) :
  |‖PhyslibColdAtoms.Scattering.flight g (x₀ + s) w₁ t -
            PhyslibColdAtoms.Scattering.flight g x₀ (PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂)
              t‖ -
        t * PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ v₁ v₂| ≤
    ‖s‖
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`
- `ht : 0 ≤ t`

## D. Clouds with a spread of velocities

### `PhyslibColdAtoms.Scattering.centre_sub`

```lean
theorem PhyslibColdAtoms.Scattering.centre_sub.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (m₁ m₂ : ℝ) (v₁ v₂ u₁ u₂ : E) :
  PhyslibColdAtoms.Scattering.centre m₁ m₂ v₁ v₂ - PhyslibColdAtoms.Scattering.centre m₁ m₂ u₁ u₂ =
    PhyslibColdAtoms.Scattering.centre m₁ m₂ (v₁ - u₁) (v₂ - u₂)
```

### `PhyslibColdAtoms.Scattering.abs_norm_sub_centre_mean_le`

**Width of the shell.** Two clouds with mean velocities `u₁`, `u₂` contain atoms with velocities
within `δ₁`, `δ₂` of the mean. Species one then comes out within `δ₁ + 2(m₂/M)δ₂` of the sphere that
belongs to the mean velocities.

```lean
theorem PhyslibColdAtoms.Scattering.abs_norm_sub_centre_mean_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {v₁ v₂ w₁ w₂ u₁ u₂ : E}
  (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) {δ₁ δ₂ : ℝ} (hδ₁ : ‖v₁ - u₁‖ ≤ δ₁)
  (hδ₂ : ‖v₂ - u₂‖ ≤ δ₂) :
  |‖w₁ - PhyslibColdAtoms.Scattering.centre m₁ m₂ u₁ u₂‖ -
        PhyslibColdAtoms.Scattering.haloRadius m₁ m₂ u₁ u₂| ≤
    δ₁ + 2 * (m₂ / (m₁ + m₂)) * δ₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`
- `hδ₁ : ‖v₁ - u₁‖ ≤ δ₁`
- `hδ₂ : ‖v₂ - u₂‖ ≤ δ₂`

### `PhyslibColdAtoms.Scattering.IsElastic.back_to_back_spread`

**What blurs the back-to-back correlation.** For clouds with mean velocities `u₁`, `u₂` the
momenta seen from the mean centre of mass add up to the deviation of the total momentum of that
pair from its mean. The spread of the relative momentum gives the shell a width but does not blur
the correlation.

```lean
theorem PhyslibColdAtoms.Scattering.IsElastic.back_to_back_spread.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  {v₁ v₂ w₁ w₂ : E} (h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂) (u₁ u₂ : E) :
  m₁ • (w₁ - PhyslibColdAtoms.Scattering.centre m₁ m₂ u₁ u₂) +
      m₂ • (w₂ - PhyslibColdAtoms.Scattering.centre m₁ m₂ u₁ u₂) =
    m₁ • (v₁ - u₁) + m₂ • (v₂ - u₂)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h : PhyslibColdAtoms.Scattering.IsElastic m₁ m₂ v₁ v₂ w₁ w₂`
