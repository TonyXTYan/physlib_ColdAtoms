# The stationary density matrix for two distinct transitions

Module `PhyslibColdAtoms.Trap.VState`, source [`PhyslibColdAtoms/Trap/VState.lean`](../../../PhyslibColdAtoms/Trap/VState.lean).

## Overview

The state order is ground, forward excited, backward excited. The
Hamiltonian drives both ground to excited transitions with the same
real coupling. Each excited level decays independently into the ground
level at unit rate. The recycling term puts the sum of the two excited
populations in the ground state. The loss term uses the projection onto
the excited subspace.

To check positivity consider an eigenvector of the stationary matrix.
The Hamiltonian commutator has zero expectation in that vector. If its
eigenvalue were negative, the positive recycling rate and the sign of
the loss term would force all three components of the vector to vanish.

## Key results

* `stationary_iff` relates the matrix equation to the eight real equations.
* `steady_generator` verifies the stationary matrix.
* `stationary_unique` proves uniqueness among Hermitian matrices of trace one.
* `density_trace` and `steady_pos` check trace and positivity.

## Hypotheses

Use the rotating-frame, independent-decay model in `VAtom`. Frequencies
are in units of the common decay rate. This calculation is stationary
and does not assume a particular time of approach to the steady state.

### `PhyslibColdAtoms.Doppler.VAtom.density`

Hermitian matrix of trace one, with ground state first.

```lean
def PhyslibColdAtoms.Doppler.VAtom.density (ρ : PhyslibColdAtoms.Doppler.VAtom.Coords) :
  Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def density (ρ : Coords) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(↑(1 - ρ.p - ρ.q) : ℂ), ⟨ρ.x, ρ.y⟩, ⟨ρ.a, ρ.b⟩;
     ⟨ρ.x, -ρ.y⟩, ↑ρ.p, ⟨ρ.e, ρ.f⟩;
     ⟨ρ.a, -ρ.b⟩, ⟨ρ.e, -ρ.f⟩, ↑ρ.q]
```

### `PhyslibColdAtoms.Doppler.VAtom.hamiltonian`

Two drives with equal matrix elements and opposite Doppler shifts.

```lean
def PhyslibColdAtoms.Doppler.VAtom.hamiltonian (g d u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def hamiltonian (g d u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, ↑g, ↑g;
     ↑g, ↑(-(d - u)), 0;
     ↑g, 0, ↑(-(d + u))]
```

### `PhyslibColdAtoms.Doppler.VAtom.ground`

Ground-state projection.

```lean
def PhyslibColdAtoms.Doppler.VAtom.ground : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def ground : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0; 0,0,0; 0,0,0]
```

### `PhyslibColdAtoms.Doppler.VAtom.excited`

Projection onto the two excited levels.

```lean
def PhyslibColdAtoms.Doppler.VAtom.excited : Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def excited : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,0; 0,1,0; 0,0,1]
```

### `PhyslibColdAtoms.Doppler.VAtom.generator`

Master equation with independent jumps from each excited state to
the common ground state.

```lean
def PhyslibColdAtoms.Doppler.VAtom.generator (g d u : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
  Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def generator (g d u : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-Complex.I) • (hamiltonian g d u * A - A * hamiltonian g d u) +
    (A 1 1 + A 2 2) • ground - (2 : ℂ)⁻¹ • (excited * A + A * excited)
```

### `PhyslibColdAtoms.Doppler.VAtom.density_trace`

The ground population complements the two excited populations to unit trace.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.density_trace (ρ : PhyslibColdAtoms.Doppler.VAtom.Coords) :
  (PhyslibColdAtoms.Doppler.VAtom.density ρ).trace = 1
```

### `PhyslibColdAtoms.Doppler.VAtom.density_hermitian`

The conjugate entries built from real coordinates make the state Hermitian.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.density_hermitian (ρ : PhyslibColdAtoms.Doppler.VAtom.Coords) :
  (PhyslibColdAtoms.Doppler.VAtom.density ρ).IsHermitian
```

### `PhyslibColdAtoms.Doppler.VAtom.stationary_iff`

The real optical Bloch equations are precisely stationarity.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.stationary_iff (g d u : ℝ)
  (ρ : PhyslibColdAtoms.Doppler.VAtom.Coords) :
  PhyslibColdAtoms.Doppler.VAtom.Stationary g d u ρ ↔
    PhyslibColdAtoms.Doppler.VAtom.generator g d u (PhyslibColdAtoms.Doppler.VAtom.density ρ) = 0
```

### `PhyslibColdAtoms.Doppler.VAtom.steady_generator`

The explicit matrix solves the stationary master equation.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.steady_generator {g : ℝ} (hg : 0 < g) (d u : ℝ) :
  PhyslibColdAtoms.Doppler.VAtom.generator g d u
      (PhyslibColdAtoms.Doppler.VAtom.density (PhyslibColdAtoms.Doppler.VAtom.steady g d u)) =
    0
```

Hypotheses:

- `hg : 0 < g`

### `PhyslibColdAtoms.Doppler.VAtom.steady_pos`

The stationary solution is a positive semidefinite matrix.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.steady_pos {g : ℝ} (hg : 0 < g) (d u : ℝ) :
  (PhyslibColdAtoms.Doppler.VAtom.density (PhyslibColdAtoms.Doppler.VAtom.steady g d u)).PosSemidef
```

Hypotheses:

- `hg : 0 < g`

### `PhyslibColdAtoms.Doppler.VAtom.stationary_unique`

The displayed solution is the only trace-one Hermitian stationary
matrix. The uniqueness statement does not require positivity as input.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.stationary_unique {g d u : ℝ} (hg : 0 < g)
  {A : Matrix (Fin 3) (Fin 3) ℂ} (ha : A.IsHermitian) (ht : A.trace = 1)
  (hs : PhyslibColdAtoms.Doppler.VAtom.generator g d u A = 0) :
  A = PhyslibColdAtoms.Doppler.VAtom.density (PhyslibColdAtoms.Doppler.VAtom.steady g d u)
```

Hypotheses:

- `hg : 0 < g`
- `ha : A.IsHermitian`
- `ht : A.trace = 1`
- `hs : PhyslibColdAtoms.Doppler.VAtom.generator g d u A = 0`
