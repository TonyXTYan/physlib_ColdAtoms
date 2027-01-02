# Entangling two neutral atoms by sequential Rydberg excitation

Module `PhyslibColdAtoms.Measurement.RydbergPulse`, source [`PhyslibColdAtoms/Measurement/RydbergPulse.lean`](../../../PhyslibColdAtoms/Measurement/RydbergPulse.lean).

## Overview

Both atoms start in the ground state. Drive Alice by π/2 and Bob by π.
If Alice is in the Rydberg state the interaction shifts Bob's upper
level by B in units of the single-atom Rabi angular frequency Ω.
The two complex amplitudes
on this branch include the phase from the trace of the Hamiltonian.

## Key results

* `leak_eq` and `leak_le` give the conditional excitation probability
  and its envelope. The unconditional population in rr is half as large.
* `prepared_cells` gives all four amplitudes after Bob swaps levels
  and Alice compensates the known phase. Double excitation stays coherent.
* `maximum` gives the largest CHSH score over all projective spin axes
  before any readout error.

## Hypotheses

The two levels follow the square pulse Hamiltonian in the rotating
frame. Addressing is local and the only interaction is the shift of rr.
Mapping both levels to stable qubit states is coherent. Phase correction
is exact and the atoms cease interacting before analysis.

### `PhyslibColdAtoms.Rydberg.blocked`

Bob's conditional π pulse. In units ħ = Ω = 1 the Hamiltonian
on this branch is [[0, 1/2], [1/2, B]].

```lean
def PhyslibColdAtoms.Rydberg.blocked (B : ℝ) (j : Fin 2) : ℂ
```

Definition:

```lean
def blocked (B : ℝ) (j : Fin 2) : ℂ :=
  ph (-B * π / 2) * pulse 1 (-B) 0 π j 0
```

### `PhyslibColdAtoms.Rydberg.leak`

Excitation probability given that Alice is already excited.

```lean
def PhyslibColdAtoms.Rydberg.leak (B : ℝ) : ℝ
```

Definition:

```lean
def leak (B : ℝ) : ℝ := Complex.normSq (blocked B 1)
```

### `PhyslibColdAtoms.Rydberg.visibility`

Magnitude of the amplitude left in Bob's ground state.

```lean
def PhyslibColdAtoms.Rydberg.visibility (B : ℝ) : ℝ
```

Definition:

```lean
def visibility (B : ℝ) : ℝ := ‖blocked B 0‖
```

### `PhyslibColdAtoms.Rydberg.leak_eq`

```lean
theorem PhyslibColdAtoms.Rydberg.leak_eq (B : ℝ) :
  PhyslibColdAtoms.Rydberg.leak B = 1 / (1 + B ^ 2) * Real.sin (√(1 + B ^ 2) * Real.pi / 2) ^ 2
```

### `PhyslibColdAtoms.Rydberg.leak_le`

```lean
theorem PhyslibColdAtoms.Rydberg.leak_le (B : ℝ) : PhyslibColdAtoms.Rydberg.leak B ≤ 1 / (1 + B ^ 2)
```

### `PhyslibColdAtoms.Rydberg.visibility_sq`

```lean
theorem PhyslibColdAtoms.Rydberg.visibility_sq (B : ℝ) :
  PhyslibColdAtoms.Rydberg.visibility B ^ 2 = 1 - PhyslibColdAtoms.Rydberg.leak B
```

### `PhyslibColdAtoms.Rydberg.visibility_mem`

```lean
theorem PhyslibColdAtoms.Rydberg.visibility_mem (B : ℝ) :
  PhyslibColdAtoms.Rydberg.visibility B ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.Rydberg.visibility_bound`

The contrast stays high for either sign of the interaction, without
assuming a favourable value of the detuned pulse area.

```lean
theorem PhyslibColdAtoms.Rydberg.visibility_bound {B : ℝ} (h : 10 ≤ |B|) :
  99 / 100 ≤ PhyslibColdAtoms.Rydberg.visibility B
```

Hypotheses:

- `h : 10 ≤ |B|`

### `PhyslibColdAtoms.Rydberg.revival`

A full detuned cycle on the shifted branch gives exact blockade
at the end of the pulse, even at finite B.

```lean
theorem PhyslibColdAtoms.Rydberg.revival : PhyslibColdAtoms.Rydberg.visibility √3 = 1
```

### `PhyslibColdAtoms.Rydberg.unshifted`

On resonance both arms of Bob's conditional pulse are identical.

```lean
theorem PhyslibColdAtoms.Rydberg.unshifted : PhyslibColdAtoms.Rydberg.visibility 0 = 0
```

### `PhyslibColdAtoms.Rydberg.leak_example`

An odd number of half cycles maximises the excitation error
at its particular detuning.

```lean
theorem PhyslibColdAtoms.Rydberg.leak_example : PhyslibColdAtoms.Rydberg.leak √120 = 1 / 121
```

### `PhyslibColdAtoms.Rydberg.sequence`

Pair amplitudes just after the two drives, before changing labels.

```lean
def PhyslibColdAtoms.Rydberg.sequence (B : ℝ) (i j : Fin 2) : ℂ
```

Definition:

```lean
def sequence (B : ℝ) (i j : Fin 2) : ℂ :=
  pulse 1 0 0 (π / 2) i 0 * (if i = 0 then pulse 1 0 0 π j 0 else blocked B j)
```

### `PhyslibColdAtoms.Rydberg.double_excitation`

The doubly excited branch counts half of the conditional error.

```lean
theorem PhyslibColdAtoms.Rydberg.double_excitation (B : ℝ) :
  Complex.normSq (PhyslibColdAtoms.Rydberg.sequence B 1 1) = PhyslibColdAtoms.Rydberg.leak B / 2
```

### `PhyslibColdAtoms.Rydberg.prepared`

Rotate Alice's excited component by the negative phase of the
surviving amplitude, exchange Bob's levels and remove a common −i.

```lean
def PhyslibColdAtoms.Rydberg.prepared (B : ℝ) (i j : Fin 2) : ℂ
```

Definition:

```lean
def prepared (B : ℝ) (i j : Fin 2) : ℂ :=
  Complex.I * (if i = 0 then 1 else ph (-(blocked B 0).arg)) * sequence B i (1 - j)
```

### `PhyslibColdAtoms.Rydberg.prepared_cells`

The logical state has support on 00, 10 and 11. In particular
the 10 component from rr has not been projected out.

```lean
theorem PhyslibColdAtoms.Rydberg.prepared_cells (B : ℝ) :
  have s := ↑(√2 / 2);
  PhyslibColdAtoms.Rydberg.prepared B 0 0 = s ∧
    PhyslibColdAtoms.Rydberg.prepared B 0 1 = 0 ∧
      PhyslibColdAtoms.Rydberg.prepared B 1 0 =
          s * PhyslibQuantumMechanics.Bragg.ph (-(PhyslibColdAtoms.Rydberg.blocked B 0).arg) *
            PhyslibColdAtoms.Rydberg.blocked B 1 ∧
        PhyslibColdAtoms.Rydberg.prepared B 1 1 = s * ↑(PhyslibColdAtoms.Rydberg.visibility B)
```

### `PhyslibColdAtoms.Rydberg.normalised`

```lean
theorem PhyslibColdAtoms.Rydberg.normalised (B : ℝ) :
  PhyslibQuantumMechanics.Bell.pairTotal (PhyslibColdAtoms.Rydberg.prepared B) = 1
```

### `PhyslibColdAtoms.Rydberg.pair`

The coherent preparation as a normalised pure two-qubit state.

```lean
def PhyslibColdAtoms.Rydberg.pair (B : ℝ) : PhyslibQuantumMechanics.TwoQubit.Ket
```

Definition:

```lean
def pair (B : ℝ) : TwoQubit.Ket where
  C := Matrix.of (prepared B)
  unit := by
    have h := congrArg Complex.ofReal (normalised B)
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Complex.star_def, Complex.mul_conj, Bell.pairTotal, Complex.ofReal_sum,
      Complex.ofReal_one, Complex.normSq_eq_norm_sq] using h
```

### `PhyslibColdAtoms.Rydberg.tangle`

Squared concurrence equals the conditional probability of avoiding
double excitation.

```lean
theorem PhyslibColdAtoms.Rydberg.tangle (B : ℝ) :
  (PhyslibColdAtoms.Rydberg.pair B).tangle = 1 - PhyslibColdAtoms.Rydberg.leak B
```

### `PhyslibColdAtoms.Rydberg.maximum`

Best score over all unit Bloch axes on the coherent state.

```lean
theorem PhyslibColdAtoms.Rydberg.maximum (B : ℝ) :
  IsGreatest
    (PhyslibQuantumMechanics.TwoQubit.scores
      (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibColdAtoms.Rydberg.pair B).state))
    (2 * √(2 - PhyslibColdAtoms.Rydberg.leak B))
```
