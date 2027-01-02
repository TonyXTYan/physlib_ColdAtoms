# From the radiative jump to pressure and recoil

Module `PhyslibColdAtoms.Trap.DopplerAtom`, source [`PhyslibColdAtoms/Trap/DopplerAtom.lean`](../../../PhyslibColdAtoms/Trap/DopplerAtom.lean).

## Overview

For a plane wave, one absorbed photon transfers momentum ħk. Under the
two-level rate model the steady force is the stationary jump rate times
this momentum. Switching on the drive from the ground state gives a
finite correction to the time integral of this rate.

For six equal beams at the centre and zero velocity, their total
saturation is the sum of the six single-beam values. The resulting rate
is exactly that of a two-level drive with the same total saturation.

## Key results

* `pressure_jump` and `pressure_limit` give the stationary push and its
  approach for an arbitrary initial state in the rotating frame.
* `axial_jump` writes the moving-atom rate model as a weighted difference
  of jump rates at the two shifted detunings.
* `transient_bound` controls the error of the integrated rate prediction.
* `impulse_eq` adds the change of excitation to count net absorption.
* `diffusion_jump` and `temperature_jump` give the axial heating rate and
  energy balance directly in terms of the stationary jump.

## Hypotheses

The radiation model uses a fixed two-level atom with a single Markovian
decay channel. Pressure assumes zero mean recoil on emission. During
a transient the rate counts completed decays. Changes in the excitation
of the atom also matter for the actual absorption impulse. The six-beam
identification is for the rate at rest in the shared-saturation model.
It does not derive six coherent drives from one Hamiltonian. For the
temperature use the linear friction and isotropic recoil assumptions
of `DopplerLimit`.

### `PhyslibColdAtoms.Doppler.pressure_jump`

One momentum ħk per completed scattering cycle recovers the stationary pressure.

```lean
theorem PhyslibColdAtoms.Doppler.pressure_jump {Γ : ℝ} (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ) :
  PhyslibColdAtoms.Doppler.pressure ħ k Γ Δ (2 * (Ω / Γ) ^ 2) =
    ħ * k *
      PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
        (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ Ω)
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibColdAtoms.Doppler.pressure_limit`

The force inferred from the decay rate tends to the stationary pressure.

```lean
theorem PhyslibColdAtoms.Doppler.pressure_limit {Γ : ℝ} (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ)
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) :
  Filter.Tendsto
    (fun t =>
      ħ * k *
        PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
          (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ))
    Filter.atTop (nhds (PhyslibColdAtoms.Doppler.pressure ħ k Γ Δ (2 * (Ω / Γ) ^ 2)))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`

### `PhyslibColdAtoms.Doppler.transient_bound`

The integrated decay rate from the ground state has a bounded switch-on transient.

```lean
theorem PhyslibColdAtoms.Doppler.transient_bound {Γ : ℝ} (hΓ : 0 < Γ) (Δ Ω : ℝ) {T : ℝ} (hT : 0 ≤ T) :
  |(∫ (t : ℝ) in 0..T,
          PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
              (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t
                PhyslibQuantumMechanics.AtomicPhysics.ground) -
            PhyslibColdAtoms.Doppler.rate Γ Δ (2 * (Ω / Γ) ^ 2)) -
        PhyslibQuantumMechanics.AtomicPhysics.excess Γ Δ Ω| ≤
    Real.exp (-(Γ * T) / 2) / 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hT : 0 ≤ T`

### `PhyslibColdAtoms.Doppler.axial_jump`

In the shared-saturation approximation evaluate two stationary
two-level atoms at opposite shifts, both with the same effective drive.
Only the fraction s / B of each total rate belongs to the axial beam.

```lean
theorem PhyslibColdAtoms.Doppler.axial_jump {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 < s) (ħ k Δ u w : ℝ) :
  have B := PhyslibColdAtoms.Doppler.shared s u w;
  have Ω := Γ * √(B / 2);
  PhyslibColdAtoms.Doppler.axial ħ k Γ Δ s u w =
    ħ * k * (s / B) *
      (PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
          (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ (Δ - Γ * u) Ω) -
        PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
          (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ (Δ + Γ * u) Ω))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 < s`

### `PhyslibColdAtoms.Doppler.effectiveDrive`

A real Rabi frequency realising the sum of the six beam saturations.

```lean
def PhyslibColdAtoms.Doppler.effectiveDrive (Γ s : ℝ) : ℝ
```

Definition:

```lean
def effectiveDrive (Γ s : ℝ) := Γ * Real.sqrt (3 * s)
```

### `PhyslibColdAtoms.Doppler.effective_saturation`

The effective Rabi frequency gives exactly six times one beam’s saturation.

```lean
theorem PhyslibColdAtoms.Doppler.effective_saturation {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) :
  6 * s = 2 * (PhyslibColdAtoms.Doppler.effectiveDrive Γ s / Γ) ^ 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.rest_jump`

All six beams together scatter at the two-level rate at the centre.

```lean
theorem PhyslibColdAtoms.Doppler.rest_jump {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (Δ : ℝ) :
  6 * PhyslibColdAtoms.Doppler.restRate Γ Δ s =
    PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
      (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ
        (PhyslibColdAtoms.Doppler.effectiveDrive Γ s))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.diffusion_jump`

Axial absorption and isotropic emission each supply one third of the
squared recoil momentum per scattered photon at rest.

```lean
theorem PhyslibColdAtoms.Doppler.diffusion_jump {Γ s : ℝ} (hΓ : 0 < Γ) (hs : 0 ≤ s) (ħ k Δ : ℝ) :
  PhyslibColdAtoms.Doppler.diffusion ħ k Γ Δ s =
    2 / 3 * (ħ * k) ^ 2 *
      PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
        (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ
          (PhyslibColdAtoms.Doppler.effectiveDrive Γ s))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Doppler.temperature_jump`

The rate needed to maintain a given axial energy is fixed by friction.

```lean
theorem PhyslibColdAtoms.Doppler.temperature_jump {Γ Δ s ħ k : ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
  (hs : 0 < s) (hΔ : Δ < 0) :
  PhyslibColdAtoms.Doppler.energy ħ Γ Δ s =
    (ħ * k) ^ 2 *
        PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
          (PhyslibQuantumMechanics.AtomicPhysics.stationary Γ Δ
            (PhyslibColdAtoms.Doppler.effectiveDrive Γ s)) /
      (3 * PhyslibColdAtoms.Doppler.damping ħ k Γ Δ s)
```

Hypotheses:

- `hħ : 0 < ħ`
- `hk : 0 < k`
- `hΓ : 0 < Γ`
- `hs : 0 < s`
- `hΔ : Δ < 0`

### `PhyslibColdAtoms.Doppler.driveForce`

The net absorption rate is the drive part of the population derivative.
Assume a single travelling wave so every net absorption transfers ħk.

```lean
def PhyslibColdAtoms.Doppler.driveForce (ħ k Γ Δ Ω : ℝ) (ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat)
  (t : ℝ) : ℝ
```

Definition:

```lean
def driveForce (ħ k Γ Δ Ω : ℝ) (ρ : Mat) (t : ℝ) :=
  ħ * k * (Ω * yCoord (propagate Γ Δ Ω t ρ) / 2)
```

### `PhyslibColdAtoms.Doppler.impulse_eq`

Net absorption equals completed decays plus the change in population.

```lean
theorem PhyslibColdAtoms.Doppler.impulse_eq {Γ : ℝ} (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ)
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) (T : ℝ) :
  ∫ (t : ℝ) in 0..T, PhyslibColdAtoms.Doppler.driveForce ħ k Γ Δ Ω ρ t =
    ħ * k *
      (PhyslibQuantumMechanics.AtomicPhysics.population
            (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω T ρ) -
          PhyslibQuantumMechanics.AtomicPhysics.population ρ +
        ∫ (t : ℝ) in 0..T,
          PhyslibQuantumMechanics.AtomicPhysics.jumpRate Γ
            (PhyslibQuantumMechanics.AtomicPhysics.propagate Γ Δ Ω t ρ))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`

### `PhyslibColdAtoms.Doppler.driveForce_limit`

Mean radiation force after switch-on converges to the steady pressure.

```lean
theorem PhyslibColdAtoms.Doppler.driveForce_limit {Γ : ℝ} (hΓ : 0 < Γ) (ħ k Δ Ω : ℝ)
  {ρ : PhyslibQuantumMechanics.AtomicPhysics.Mat} (hρ : Matrix.PosSemidef ρ)
  (h1 : Matrix.trace ρ = 1) :
  Filter.Tendsto (PhyslibColdAtoms.Doppler.driveForce ħ k Γ Δ Ω ρ) Filter.atTop
    (nhds (PhyslibColdAtoms.Doppler.pressure ħ k Γ Δ (2 * (Ω / Γ) ^ 2)))
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hρ : Matrix.PosSemidef ρ`
- `h1 : Matrix.trace ρ = 1`
