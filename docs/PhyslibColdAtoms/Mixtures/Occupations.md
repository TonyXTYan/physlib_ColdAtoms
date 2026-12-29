# Occupation sectors of a Bose–Fermi mixture

Module `PhyslibColdAtoms.Mixtures.Occupations`, source [`PhyslibColdAtoms/Mixtures/Occupations.lean`](../../../PhyslibColdAtoms/Mixtures/Occupations.lean).

## Overview

A configuration lists the occupation of each boson mode and the set of occupied
fermion modes. With finitely many modes and fixed populations only finitely many
configurations remain. Their span inherits its scalar product from Fock space.

## Key results

* `mem_sector_iff` characterises this span by the two total number operators.
* `exists_unit` constructs a state of norm one for any allowed populations.
* `boson_move` and `fermion_move` show that moving one atom between modes
  preserves the sector.

## Hypotheses

The two species can have different mode sets. For the finite-dimensional
construction both are finite. The order of the fermion modes fixes the sign
convention for the kets. A mode can hold any number of bosons or at most one
fermion of the specified kind.

### `PhyslibColdAtoms.Mixtures.Configuration`

A configuration with a total of `n` bosons and `m` fermions.

```lean
abbrev PhyslibColdAtoms.Mixtures.Configuration.{u_1, u_2} (B : Type u_1) (F : Type u_2) [Fintype B]
  (n m : ℕ) : Type (max 0 u_1 u_2)
```

Definition:

```lean
abbrev Configuration := {i : Label B F // (∑ p, i.2 p) = n ∧ i.1.card = m}
```

### `PhyslibColdAtoms.Mixtures.sector`

The span of the occupation kets with the specified populations.

```lean
def PhyslibColdAtoms.Mixtures.sector.{u_1, u_2} (B : Type u_1) (F : Type u_2) [Fintype B] (n m : ℕ) :
  Submodule ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
def sector : Submodule ℂ (Fock B F) :=
  Submodule.span ℂ (Set.range fun i : Configuration B F n m => Fock.ket i.val)
```

### `PhyslibColdAtoms.Mixtures.finiteConfiguration`

A configuration is determined by a fermion subset and boson occupations
between zero and `n`.

```lean
instance PhyslibColdAtoms.Mixtures.finiteConfiguration.{u_1, u_2} (B : Type u_1) (F : Type u_2) [Fintype B]
  (n m : ℕ) [Fintype F] : Finite (PhyslibColdAtoms.Mixtures.Configuration B F n m)
```

### `PhyslibColdAtoms.Mixtures.sectorFiniteDimensional`

Fixed populations give a finite-dimensional subspace even though the full
Fock space has no upper bound on boson occupation.

```lean
instance PhyslibColdAtoms.Mixtures.sectorFiniteDimensional.{u_1, u_2} (B : Type u_1) (F : Type u_2)
  [Fintype B] (n m : ℕ) [Fintype F] :
  FiniteDimensional ℂ ↥(PhyslibColdAtoms.Mixtures.sector B F n m)
```

### `PhyslibColdAtoms.Mixtures.sectorCompleteSpace`

Every fixed sector is complete for the Fock norm.

```lean
instance PhyslibColdAtoms.Mixtures.sectorCompleteSpace.{u_1, u_2} (B : Type u_1) (F : Type u_2) [Fintype B]
  (n m : ℕ) [Fintype F] : CompleteSpace ↥(PhyslibColdAtoms.Mixtures.sector B F n m)
```

### `PhyslibColdAtoms.Mixtures.ket_mem`

An occupation ket belongs to the sector with the corresponding totals.

```lean
theorem PhyslibColdAtoms.Mixtures.ket_mem.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B] {n m : ℕ}
  {i : PhyslibQuantumMechanics.ManyParticles.Label B F} (hb : ∑ p, i.2 p = n) (hf : i.1.card = m) :
  PhyslibQuantumMechanics.ManyParticles.Fock.ket i ∈ PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hb : ∑ p, i.2 p = n`
- `hf : i.1.card = m`

### `PhyslibColdAtoms.Mixtures.map_mem`

A linear map preserves a sector if it does so on the occupation kets.

```lean
theorem PhyslibColdAtoms.Mixtures.map_mem.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B] {n m : ℕ}
  {x : PhyslibQuantumMechanics.ManyParticles.Fock B F}
  (T : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F))
  (h :
    ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F),
      ∑ p, i.2 p = n →
        i.1.card = m →
          T (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) ∈
            PhyslibColdAtoms.Mixtures.sector B F n m)
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) :
  T x ∈ PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `h : ∀ (i : PhyslibQuantumMechanics.ManyParticles.Label B F), ∑ p, i.2 p = n → i.1.card = m → T (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) ∈ PhyslibColdAtoms.Mixtures.sector B F n m`
- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.exists_unit`

A unit vector for every allowed fermion population, with all bosons in
one chosen mode.

```lean
theorem PhyslibColdAtoms.Mixtures.exists_unit.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B] {m : ℕ}
  [DecidableEq B] [LinearOrder F] [Fintype F] (p : B) (n : ℕ) (hm : m ≤ Fintype.card F) :
  ∃ x, ‖x‖ = 1
```

Hypotheses:

- `hm : m ≤ Fintype.card F`

### `PhyslibColdAtoms.Mixtures.boson_move`

Move a boson from `q` to `p`. An empty input mode gives the zero vector.

```lean
theorem PhyslibColdAtoms.Mixtures.boson_move.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B] {n m : ℕ}
  {x : PhyslibQuantumMechanics.ManyParticles.Fock B F} [DecidableEq B]
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) (p q : B) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.raise p)
      ((PhyslibQuantumMechanics.ManyParticles.Fock.lower q) x) ∈
    PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.fermion_move`

Move a fermion from `l` to `k`. Pauli exclusion is built into the
creation operator, including when `k = l`.

```lean
theorem PhyslibColdAtoms.Mixtures.fermion_move.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  {n m : ℕ} {x : PhyslibQuantumMechanics.ManyParticles.Fock B F} [LinearOrder F]
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) (k l : F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.fill k)
      ((PhyslibQuantumMechanics.ManyParticles.Fock.empty l) x) ∈
    PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.bosonNumber`

The sum of the boson number operators over all modes.

```lean
def PhyslibColdAtoms.Mixtures.bosonNumber.{u_3, u_4} (B : Type u_3) (F : Type u_4) [Fintype B] :
  Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
def bosonNumber (B F : Type*) [Fintype B] : Module.End ℂ (Fock B F) :=
  ∑ p : B, Fock.raise p * Fock.lower p
```

### `PhyslibColdAtoms.Mixtures.fermionNumber`

The sum of the fermion number operators over all modes.

```lean
def PhyslibColdAtoms.Mixtures.fermionNumber.{u_3, u_4} (B : Type u_3) (F : Type u_4) [Fintype F]
  [LinearOrder F] : Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
def fermionNumber (B F : Type*) [Fintype F] [LinearOrder F] : Module.End ℂ (Fock B F) :=
  ∑ k : F, Fock.fill k * Fock.empty k
```

### `PhyslibColdAtoms.Mixtures.bosonNumber_ket`

Each boson contributes one to the total number on an occupation ket.

```lean
theorem PhyslibColdAtoms.Mixtures.bosonNumber_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [DecidableEq B] [LinearOrder F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibColdAtoms.Mixtures.bosonNumber B F) (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    ↑(∑ p, i.2 p) • PhyslibQuantumMechanics.ManyParticles.Fock.ket i
```

### `PhyslibColdAtoms.Mixtures.fermionNumber_ket`

Each occupied fermion mode contributes one to the total.

```lean
theorem PhyslibColdAtoms.Mixtures.fermionNumber_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2} [DecidableEq B]
  [LinearOrder F] [Fintype F] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibColdAtoms.Mixtures.fermionNumber B F) (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    ↑i.1.card • PhyslibQuantumMechanics.ManyParticles.Fock.ket i
```

### `PhyslibColdAtoms.Mixtures.mem_sector_iff`

Fixing both total numbers is equivalent to restricting the occupation
basis. There are no further restrictions on superpositions in the sector.

```lean
theorem PhyslibColdAtoms.Mixtures.mem_sector_iff.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  {n m : ℕ} {x : PhyslibQuantumMechanics.ManyParticles.Fock B F} [DecidableEq B] [LinearOrder F]
  [Fintype F] :
  x ∈ PhyslibColdAtoms.Mixtures.sector B F n m ↔
    (PhyslibColdAtoms.Mixtures.bosonNumber B F) x = ↑n • x ∧
      (PhyslibColdAtoms.Mixtures.fermionNumber B F) x = ↑m • x
```
