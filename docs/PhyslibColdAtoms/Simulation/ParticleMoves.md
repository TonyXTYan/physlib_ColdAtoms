# Moves of particles that keep the books exactly

Module `PhyslibColdAtoms.Simulation.ParticleMoves`, source [`PhyslibColdAtoms/Simulation/ParticleMoves.lean`](../../../PhyslibColdAtoms/Simulation/ParticleMoves.lean).

## Overview

Between collisions, the particles of a simulated cloud fly in the trap, are pushed by a mean field,
and are turned back at a surface. Afterwards a small amount of energy may have to be taken from the
cloud. Each of these moves is elementary, and each has something it keeps exactly at any step
length.

## Key results

* `flight_energy`, `flight_flight` : the flight in a harmonic trap is exact, so it keeps the energy
  of every atom and composes.
* `step_reverse` : kick, flight, kick runs backwards when the velocities are turned round.
* `reflect_norm`, `reflect_reflect`, `inner_reflect` : a mirror keeps the kinetic energy, undoes
  itself and turns the motion through the surface round.
* `rescale_energy`, `rescale_momentum` : shrinking all velocities about their mean by
  `√(1 - w/K)` takes exactly the energy `w` and no momentum, `K` the kinetic energy of the relative
  motion.

## A. Flight and kick

### `PhyslibColdAtoms.Simulation.flight`

Flight for the time `t` along one axis of a harmonic trap.

```lean
def PhyslibColdAtoms.Simulation.flight (ω t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
noncomputable def flight (ω t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos (ω * t) + p.2 / ω * Real.sin (ω * t),
    -p.1 * ω * Real.sin (ω * t) + p.2 * Real.cos (ω * t))
```

### `PhyslibColdAtoms.Simulation.flight_energy`

**Every atom keeps its energy** `(v² + ω²x²)/2`.

```lean
theorem PhyslibColdAtoms.Simulation.flight_energy {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (p : ℝ × ℝ) :
  (PhyslibColdAtoms.Simulation.flight ω t p).2 ^ 2 +
      ω ^ 2 * (PhyslibColdAtoms.Simulation.flight ω t p).1 ^ 2 =
    p.2 ^ 2 + ω ^ 2 * p.1 ^ 2
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibColdAtoms.Simulation.flight_flight`

Two flights are one: no error from the length of the step.

```lean
theorem PhyslibColdAtoms.Simulation.flight_flight {ω : ℝ} (hω : ω ≠ 0) (s t : ℝ) (p : ℝ × ℝ) :
  PhyslibColdAtoms.Simulation.flight ω s (PhyslibColdAtoms.Simulation.flight ω t p) =
    PhyslibColdAtoms.Simulation.flight ω (t + s) p
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibColdAtoms.Simulation.kick`

Kick by the force field `f` for the time `t`.

```lean
def PhyslibColdAtoms.Simulation.kick (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def kick (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + t * f p.1)
```

### `PhyslibColdAtoms.Simulation.turn`

Velocity turned round.

```lean
def PhyslibColdAtoms.Simulation.turn (p : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
def turn (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
```

### `PhyslibColdAtoms.Simulation.particleStep`

Half a kick, a flight, half a kick.

```lean
def PhyslibColdAtoms.Simulation.particleStep (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ
```

Definition:

```lean
noncomputable def particleStep (ω : ℝ) (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  kick f (t / 2) (flight ω t (kick f (t / 2) p))
```

### `PhyslibColdAtoms.Simulation.step_reverse`

**The step runs backwards** when the velocity is turned round, exactly and for any force.

```lean
theorem PhyslibColdAtoms.Simulation.step_reverse {ω : ℝ} (hω : ω ≠ 0) (f : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
  PhyslibColdAtoms.Simulation.particleStep ω f t
      (PhyslibColdAtoms.Simulation.turn (PhyslibColdAtoms.Simulation.particleStep ω f t p)) =
    PhyslibColdAtoms.Simulation.turn p
```

Hypotheses:

- `hω : ω ≠ 0`

## B. Mirror

### `PhyslibColdAtoms.Simulation.reflect`

Mirror image of the velocity `v` at a surface with normal `n`.

```lean
def PhyslibColdAtoms.Simulation.reflect.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (n v : V) : V
```

Definition:

```lean
noncomputable def reflect (n v : V) : V := v - (2 * inner ℝ v n / ‖n‖ ^ 2) • n
```

### `PhyslibColdAtoms.Simulation.inner_reflect`

```lean
theorem PhyslibColdAtoms.Simulation.inner_reflect.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {n : V} (hn : n ≠ 0) (v : V) :
  inner ℝ (PhyslibColdAtoms.Simulation.reflect n v) n = -inner ℝ v n
```

Hypotheses:

- `hn : n ≠ 0`

### `PhyslibColdAtoms.Simulation.reflect_reflect`

The mirror undoes itself.

```lean
theorem PhyslibColdAtoms.Simulation.reflect_reflect.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {n : V} (hn : n ≠ 0) (v : V) :
  PhyslibColdAtoms.Simulation.reflect n (PhyslibColdAtoms.Simulation.reflect n v) = v
```

Hypotheses:

- `hn : n ≠ 0`

### `PhyslibColdAtoms.Simulation.reflect_norm`

It keeps the kinetic energy, so with the place also the whole energy of the atom.

```lean
theorem PhyslibColdAtoms.Simulation.reflect_norm.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {n : V} (hn : n ≠ 0) (v : V) :
  ‖PhyslibColdAtoms.Simulation.reflect n v‖ = ‖v‖
```

Hypotheses:

- `hn : n ≠ 0`

## C. Taking energy from a cloud

### `PhyslibColdAtoms.Simulation.meanVelocity`

Mean velocity of the atoms in `s`.

```lean
def PhyslibColdAtoms.Simulation.meanVelocity.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ι : Type u_2} (s : Finset ι) (v : ι → V) : V
```

Definition:

```lean
noncomputable def meanVelocity : V := (#s : ℝ)⁻¹ • ∑ j ∈ s, v j
```

### `PhyslibColdAtoms.Simulation.rescale`

Velocities about their mean, times `q`.

```lean
def PhyslibColdAtoms.Simulation.rescale.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ι : Type u_2} (s : Finset ι) (v : ι → V) (q : ℝ) (j : ι) : V
```

Definition:

```lean
noncomputable def rescale (q : ℝ) (j : ι) : V := meanVelocity s v + q • (v j - meanVelocity s v)
```

### `PhyslibColdAtoms.Simulation.sum_sub_mean`

```lean
theorem PhyslibColdAtoms.Simulation.sum_sub_mean.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ι : Type u_2} {s : Finset ι} (v : ι → V) (hs : s.Nonempty) :
  ∑ j ∈ s, (v j - PhyslibColdAtoms.Simulation.meanVelocity s v) = 0
```

Hypotheses:

- `hs : s.Nonempty`

### `PhyslibColdAtoms.Simulation.rescale_momentum`

The momentum does not change.

```lean
theorem PhyslibColdAtoms.Simulation.rescale_momentum.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ι : Type u_2} {s : Finset ι} (v : ι → V) (hs : s.Nonempty) (q : ℝ) :
  ∑ j ∈ s, PhyslibColdAtoms.Simulation.rescale s v q j = ∑ j ∈ s, v j
```

Hypotheses:

- `hs : s.Nonempty`

### `PhyslibColdAtoms.Simulation.rescale_energy`

**The kinetic energy changes by exactly `-w`**, `K` the energy of the relative motion.

```lean
theorem PhyslibColdAtoms.Simulation.rescale_energy.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ι : Type u_2} {s : Finset ι} (v : ι → V) (hs : s.Nonempty) {w : ℝ}
  (hK : 0 < ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2)
  (hw : w ≤ ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2) :
  ∑ j ∈ s,
      ‖PhyslibColdAtoms.Simulation.rescale s v
              (√(1 - w / ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2))
              j‖ ^
          2 /
        2 =
    ∑ j ∈ s, ‖v j‖ ^ 2 / 2 - w
```

Hypotheses:

- `hs : s.Nonempty`
- `hK : 0 < ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2`
- `hw : w ≤ ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2`
