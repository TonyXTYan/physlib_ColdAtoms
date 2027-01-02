# Two independent emissions in a V atom

Module `PhyslibColdAtoms.Trap.VChannel`, source [`PhyslibColdAtoms/Trap/VChannel.lean`](../../../PhyslibColdAtoms/Trap/VChannel.lean).

## Overview

The two excited levels emit into distinct channels. Their gain terms
return the two populations to the ground state. Their losses add to
the anticommutator with the projector onto the excited subspace.

## Key results

* `generator_eq` identifies the three-level generator with the general
  Lindblad generator, including the off-diagonal terms.
* `fixed` shows that the stationary coordinates are fixed by the
  matrix exponential at every time.
* `unique_stationary` excludes a second trace-one Hermitian steady state.
* `bright_population` gives a two-level check at zero velocity.
  Two equal couplings g drive one bright superposition at Rabi frequency
  2√2 g in linewidth units.

## Hypotheses

The transition frequencies in the rotating frame are fixed. Use
linewidth units, equal real positive couplings and independent decays
to the same ground level. The bright-state comparison is at rest.

### `PhyslibColdAtoms.Doppler.VAtom.jumps`

One lowering operator for each of the two transitions.

```lean
def PhyslibColdAtoms.Doppler.VAtom.jumps : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
```

Definition:

```lean
def jumps : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0,1,0; 0,0,0; 0,0,0], !![0,0,1; 0,0,0; 0,0,0]]
```

### `PhyslibColdAtoms.Doppler.VAtom.hamiltonian_hermitian`

Both real couplings are symmetric at every Doppler shift.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.hamiltonian_hermitian (g d u : ℝ) :
  (PhyslibColdAtoms.Doppler.VAtom.hamiltonian g d u).IsHermitian
```

### `PhyslibColdAtoms.Doppler.VAtom.generator_eq`

Summing the two independent dissipators recovers the generator used for the stationary solution.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.generator_eq (g d u : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
  (PhyslibQuantumMechanics.Lindblad.generator (PhyslibColdAtoms.Doppler.VAtom.hamiltonian g d u)
        PhyslibColdAtoms.Doppler.VAtom.jumps)
      A =
    PhyslibColdAtoms.Doppler.VAtom.generator g d u A
```

### `PhyslibColdAtoms.Doppler.VAtom.fixed`

Evolution of the steady state by the two-jump channel.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.fixed {g : ℝ} (hg : 0 < g) (d u t : ℝ) :
  (PhyslibQuantumMechanics.Lindblad.evolve (PhyslibColdAtoms.Doppler.VAtom.hamiltonian g d u)
        PhyslibColdAtoms.Doppler.VAtom.jumps t)
      (PhyslibColdAtoms.Doppler.VAtom.density (PhyslibColdAtoms.Doppler.VAtom.steady g d u)) =
    PhyslibColdAtoms.Doppler.VAtom.density (PhyslibColdAtoms.Doppler.VAtom.steady g d u)
```

Hypotheses:

- `hg : 0 < g`

### `PhyslibColdAtoms.Doppler.VAtom.bright_population`

The two stationary populations at rest add to the excited fraction
of a single bright transition with the sum of the two intensities.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.bright_population {g : ℝ} (hg : 0 < g) (d : ℝ) :
  (PhyslibColdAtoms.Doppler.VAtom.steady g d 0).p +
      (PhyslibColdAtoms.Doppler.VAtom.steady g d 0).q =
    PhyslibQuantumMechanics.AtomicPhysics.excitation 1 d (2 * √2 * g)
```

Hypotheses:

- `hg : 0 < g`

### `PhyslibColdAtoms.Doppler.VAtom.unique_stationary`

Uniqueness includes matrices specified directly, with no choice of coordinates.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.unique_stationary {g d u : ℝ} (hg : 0 < g)
  {A : Matrix (Fin 3) (Fin 3) ℂ} (hh : A.IsHermitian) (ht : A.trace = 1)
  (hz :
    (PhyslibQuantumMechanics.Lindblad.generator (PhyslibColdAtoms.Doppler.VAtom.hamiltonian g d u)
          PhyslibColdAtoms.Doppler.VAtom.jumps)
        A =
      0) :
  A = PhyslibColdAtoms.Doppler.VAtom.density (PhyslibColdAtoms.Doppler.VAtom.steady g d u)
```

Hypotheses:

- `hg : 0 < g`
- `hh : A.IsHermitian`
- `ht : A.trace = 1`
- `hz : (PhyslibQuantumMechanics.Lindblad.generator (PhyslibColdAtoms.Doppler.VAtom.hamiltonian g d u) PhyslibColdAtoms.Doppler.VAtom.jumps) A = 0`
