# Kinetic energy of a cloud in a moving frame

Module `PhyslibColdAtoms.Simulation.MovingFrame`, source [`PhyslibColdAtoms/Simulation/MovingFrame.lean`](../../../PhyslibColdAtoms/Simulation/MovingFrame.lean).

A simulated cloud can have particles of different masses, or one entry for each velocity bin.
In the latter case `m j` is the total mass in bin `j`. Empty bins have zero weight.

An observer moving at velocity `u` measures velocities `v j - u`. The momentum changes by
`-M u` and the kinetic energy by `-P·u + M‖u‖²/2`, where `P` is the laboratory momentum and
`M` the total mass. For `M > 0` the unique frame of least energy moves at `P/M`. These laws
use only the velocities at one instant and hold in any real inner product space.

For particles of unit mass, the rescaling in `ParticleMoves` takes the same energy from
the cloud in every frame.

### `PhyslibColdAtoms.Simulation.frameEnergy`

Kinetic energy measured by an observer with velocity `u`.

```lean
def PhyslibColdAtoms.Simulation.frameEnergy.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] (s : Finset ι) (m : ι → ℝ) (v : ι → V) (u : V) : ℝ
```

Definition:

```lean
noncomputable def frameEnergy (u : V) : ℝ :=
  ∑ j ∈ s, m j * ‖v j - u‖ ^ 2 / 2
```

### `PhyslibColdAtoms.Simulation.centreVelocity`

Velocity of the centre of mass, for a cloud of nonzero total mass.

```lean
def PhyslibColdAtoms.Simulation.centreVelocity.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (m : ι → ℝ) (v : ι → V) : V
```

Definition:

```lean
noncomputable def centreVelocity : V :=
  (∑ j ∈ s, m j)⁻¹ • ∑ j ∈ s, m j • v j
```

### `PhyslibColdAtoms.Simulation.momentum_in_frame`

The total momentum changes by `-M u`.

```lean
theorem PhyslibColdAtoms.Simulation.momentum_in_frame.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (m : ι → ℝ) (v : ι → V) (u : V) :
  ∑ j ∈ s, m j • (v j - u) = ∑ j ∈ s, m j • v j - (∑ j ∈ s, m j) • u
```

### `PhyslibColdAtoms.Simulation.energy_in_frame`

The Galilean transformation of kinetic energy with the momentum in the laboratory frame.

```lean
theorem PhyslibColdAtoms.Simulation.energy_in_frame.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (m : ι → ℝ) (v : ι → V) (u : V) :
  PhyslibColdAtoms.Simulation.frameEnergy s m v u =
    PhyslibColdAtoms.Simulation.frameEnergy s m v 0 - inner ℝ (∑ j ∈ s, m j • v j) u +
      (∑ j ∈ s, m j) * ‖u‖ ^ 2 / 2
```

### `PhyslibColdAtoms.Simulation.momentum_eq_mass_smul_centreVelocity`

For nonzero total mass, the centre of mass carries the whole laboratory momentum.

```lean
theorem PhyslibColdAtoms.Simulation.momentum_eq_mass_smul_centreVelocity.{u_1, u_2} {ι : Type u_1}
  {V : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (m : ι → ℝ)
  (v : ι → V) (hM : ∑ j ∈ s, m j ≠ 0) :
  ∑ j ∈ s, m j • v j = (∑ j ∈ s, m j) • PhyslibColdAtoms.Simulation.centreVelocity s m v
```

Hypotheses:

- `hM : ∑ j ∈ s, m j ≠ 0`

### `PhyslibColdAtoms.Simulation.energy_about_centre`

The excess energy over that in the centre-of-mass frame is exactly `M‖u - P/M‖²/2`
when the total mass is nonzero.

```lean
theorem PhyslibColdAtoms.Simulation.energy_about_centre.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (m : ι → ℝ) (v : ι → V)
  (hM : ∑ j ∈ s, m j ≠ 0) (u : V) :
  PhyslibColdAtoms.Simulation.frameEnergy s m v u =
    PhyslibColdAtoms.Simulation.frameEnergy s m v
        (PhyslibColdAtoms.Simulation.centreVelocity s m v) +
      (∑ j ∈ s, m j) * ‖u - PhyslibColdAtoms.Simulation.centreVelocity s m v‖ ^ 2 / 2
```

Hypotheses:

- `hM : ∑ j ∈ s, m j ≠ 0`

### `PhyslibColdAtoms.Simulation.frameEnergy_min_iff`

For positive total mass, the centre-of-mass frame is the unique frame of least energy.

```lean
theorem PhyslibColdAtoms.Simulation.frameEnergy_min_iff.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (m : ι → ℝ) (v : ι → V)
  (hM : 0 < ∑ j ∈ s, m j) (u : V) :
  (∀ (w : V),
      PhyslibColdAtoms.Simulation.frameEnergy s m v u ≤
        PhyslibColdAtoms.Simulation.frameEnergy s m v w) ↔
    u = PhyslibColdAtoms.Simulation.centreVelocity s m v
```

Hypotheses:

- `hM : 0 < ∑ j ∈ s, m j`

### `PhyslibColdAtoms.Simulation.centreVelocity_one`

For unit masses the centre moves with the mean used in `rescale`.

```lean
theorem PhyslibColdAtoms.Simulation.centreVelocity_one.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (v : ι → V) :
  PhyslibColdAtoms.Simulation.centreVelocity s (fun x => 1) v =
    PhyslibColdAtoms.Simulation.meanVelocity s v
```

### `PhyslibColdAtoms.Simulation.rescale_energy_in_frame`

Rescaling a nonempty cloud of unit masses takes the same energy `w` in every frame.
The kinetic energy of the relative motion must be positive and at least `w`.

```lean
theorem PhyslibColdAtoms.Simulation.rescale_energy_in_frame.{u_1, u_2} {ι : Type u_1} {V : Type u_2}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι) (v : ι → V) (hs : s.Nonempty)
  {w : ℝ} (hK : 0 < ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2)
  (hw : w ≤ ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2) (u : V) :
  PhyslibColdAtoms.Simulation.frameEnergy s (fun x => 1)
      (PhyslibColdAtoms.Simulation.rescale s v
        √(1 - w / ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2))
      u =
    PhyslibColdAtoms.Simulation.frameEnergy s (fun x => 1) v u - w
```

Hypotheses:

- `hs : s.Nonempty`
- `hK : 0 < ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2`
- `hw : w ≤ ∑ j ∈ s, ‖v j - PhyslibColdAtoms.Simulation.meanVelocity s v‖ ^ 2 / 2`
