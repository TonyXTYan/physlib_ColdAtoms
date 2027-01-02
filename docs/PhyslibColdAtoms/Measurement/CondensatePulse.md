# Collective equatorial rotations in a two-component condensate

Module `PhyslibColdAtoms.Measurement.CondensatePulse`, source [`PhyslibColdAtoms/Measurement/CondensatePulse.lean`](../../../PhyslibColdAtoms/Measurement/CondensatePulse.lean).

## Overview

Each site has a single spatial mode with two spin states. Represent a
spin string by the subset of slots in the second state. The slots are
tensor indices. The physical states considered here are symmetric under
permutations of these indices. The apparatus uses a common pulse and
counts atoms in each port, without resolving individual slots.

## Key results

* `pulse_unitary` verifies the tensor power of the equatorial analyser.
* `pulse_up` and `pulse_down` give its two fully polarised columns.
  The latter accumulates N times the single-atom phase, with a relative
  sign fixed by the parity of the second-port count.

The pulse is ideal and homogeneous within the cloud. The analyser rows
are eigenbras of the equatorial spin at the specified azimuth.

### `PhyslibColdAtoms.CondensateBell.StringAt`

Spin strings with a fixed total number of atoms.

```lean
abbrev PhyslibColdAtoms.CondensateBell.StringAt (N : ℕ) : Type
```

Definition:

```lean
abbrev StringAt (N : ℕ) := Finset (Fin N)
```

### `PhyslibColdAtoms.CondensateBell.bits`

View a subset as a binary string.

```lean
def PhyslibColdAtoms.CondensateBell.bits (N : ℕ) :
  PhyslibColdAtoms.CondensateBell.StringAt N ≃ (Fin N → Bool)
```

Definition:

```lean
def bits (N : ℕ) : StringAt N ≃ (Fin N → Bool) where
  toFun s i := decide (i ∈ s)
  invFun b := univ.filter fun i => b i
  left_inv s := by ext i; simp
  right_inv b := by funext i; simp
```

### `PhyslibColdAtoms.CondensateBell.pulse`

Tensor power of the single-spin basis change.

```lean
def PhyslibColdAtoms.CondensateBell.pulse (N : ℕ) (α : ℝ) :
  Matrix (PhyslibColdAtoms.CondensateBell.StringAt N) (PhyslibColdAtoms.CondensateBell.StringAt N) ℂ
```

Definition:

```lean
def pulse (N : ℕ) (α : ℝ) : Matrix (StringAt N) (StringAt N) ℂ :=
  of fun s t => ∏ i, Multipartite.analyser α (bits N s i) (bits N t i)
```

### `PhyslibColdAtoms.CondensateBell.pulse_unitary`

```lean
theorem PhyslibColdAtoms.CondensateBell.pulse_unitary (N : ℕ) (α : ℝ) :
  PhyslibColdAtoms.CondensateBell.pulse N α ∈ 𝐔[PhyslibColdAtoms.CondensateBell.StringAt N]
```

### `PhyslibColdAtoms.CondensateBell.pulse_up`

```lean
theorem PhyslibColdAtoms.CondensateBell.pulse_up (N : ℕ) (α : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N) :
  PhyslibColdAtoms.CondensateBell.pulse N α s ∅ = PhyslibQuantumMechanics.Multipartite.coeff ^ N
```

### `PhyslibColdAtoms.CondensateBell.pulse_down`

Each negative port contributes one minus sign on the down branch.

```lean
theorem PhyslibColdAtoms.CondensateBell.pulse_down (N : ℕ) (α : ℝ)
  (s : PhyslibColdAtoms.CondensateBell.StringAt N) :
  PhyslibColdAtoms.CondensateBell.pulse N α s Finset.univ =
    PhyslibQuantumMechanics.Multipartite.coeff ^ N *
        ↑(PhyslibQuantumMechanics.Circuit.sign
            (PhyslibColdAtoms.CondensateBell.parity (Finset.card s))) *
      PhyslibQuantumMechanics.Bragg.ph (-(↑N * α))
```
