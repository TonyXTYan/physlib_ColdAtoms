# One-body motion and two-body collisions in a Bose–Fermi mixture

Module `PhyslibColdAtoms.Mixtures.Collisions`, source [`PhyslibColdAtoms/Mixtures/Collisions.lean`](../../../PhyslibColdAtoms/Mixtures/Collisions.lean).

## Overview

Each one-body matrix multiplies terms of the form `a†ᵢ aⱼ`. Each matrix of
collisions multiplies terms of the form `a†ᵢ c†ₖ cₗ aⱼ`. The left pair of
indices labels the outgoing modes and the right pair the incoming modes.
The same construction works for two bosons, one of each kind, or two fermions.
For identical particles the indices run over ordered pairs. Any conventional
factor of one half is included in the matrix elements.

## Key results

* `boson_collision`, `mixed_collision` and `fermion_collision` reduce the
  conservation of both particle numbers to the one-body case.
* `Coefficients.preserves` proves that even a sum of all five kinds of terms
  leaves each occupation sector invariant.
* `Coefficients.symmetric` establishes symmetry on the full algebraic Fock space.

## Hypotheses

There are finitely many modes. The matrices can be dense and complex.
Number conservation needs only the displayed operator order and equal numbers
of creation and annihilation operators for each species. Symmetry needs
Hermitian matrices. The matrix elements are inputs to this model.

### `PhyslibColdAtoms.Mixtures.boson_collision`

Two bosons scatter without changing either total. The term subtracted
from the product of the two moves is the contraction from the commutator.

```lean
theorem PhyslibColdAtoms.Mixtures.boson_collision.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [DecidableEq B] [LinearOrder F] {n m : ℕ} {x : PhyslibQuantumMechanics.ManyParticles.Fock B F}
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) (p q r s : B) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.raise p)
      ((PhyslibQuantumMechanics.ManyParticles.Fock.raise q)
        ((PhyslibQuantumMechanics.ManyParticles.Fock.lower s)
          ((PhyslibQuantumMechanics.ManyParticles.Fock.lower r) x))) ∈
    PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.mixed_collision`

A boson and a fermion scatter. Commuting the boson annihilator through
the two fermion operators reduces this to two one-body moves.

```lean
theorem PhyslibColdAtoms.Mixtures.mixed_collision.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [DecidableEq B] [LinearOrder F] {n m : ℕ} {x : PhyslibQuantumMechanics.ManyParticles.Fock B F}
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) (p : B) (k : F) (q : B) (l : F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.raise p)
      ((PhyslibQuantumMechanics.ManyParticles.Fock.fill k)
        ((PhyslibQuantumMechanics.ManyParticles.Fock.empty l)
          ((PhyslibQuantumMechanics.ManyParticles.Fock.lower q) x))) ∈
    PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.fermion_collision`

For two fermions the signs from normal ordering and interchanging
the two annihilation operators cancel.

```lean
theorem PhyslibColdAtoms.Mixtures.fermion_collision.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [DecidableEq B] [LinearOrder F] {n m : ℕ} {x : PhyslibQuantumMechanics.ManyParticles.Fock B F}
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) (i j k l : F) :
  (PhyslibQuantumMechanics.ManyParticles.Fock.fill i)
      ((PhyslibQuantumMechanics.ManyParticles.Fock.fill j)
        ((PhyslibQuantumMechanics.ManyParticles.Fock.empty l)
          ((PhyslibQuantumMechanics.ManyParticles.Fock.empty k) x))) ∈
    PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.block`

Sum of transitions, with row for the final modes and column for the
initial modes. The operators act on the algebraic Fock space in applications.

```lean
def PhyslibColdAtoms.Mixtures.block.{u_3, u_4} {E : Type u_3} {ι : Type u_4} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [Fintype ι] (V : Matrix ι ι ℂ) (C A : ι → Module.End ℂ E) : Module.End ℂ E
```

Definition:

```lean
def block [Fintype ι] (V : Matrix ι ι ℂ) (C A : ι → Module.End ℂ E) : Module.End ℂ E :=
  ∑ i, ∑ j, V i j • (C i * A j)
```

### `PhyslibColdAtoms.Mixtures.createTwo`

Simultaneous creation uses the displayed order of the outgoing modes.

```lean
def PhyslibColdAtoms.Mixtures.createTwo.{u_3, u_4, u_5} {E : Type u_3} {ι : Type u_4} {κ : Type u_5}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (C : ι → Module.End ℂ E) (D : κ → Module.End ℂ E)
  (i : ι × κ) : Module.End ℂ E
```

Definition:

```lean
def createTwo (C : ι → Module.End ℂ E) (D : κ → Module.End ℂ E)
    (i : ι × κ) : Module.End ℂ E := C i.1 * D i.2
```

### `PhyslibColdAtoms.Mixtures.removeTwo`

Annihilation in the reverse operator order gives the adjoint, also
when both operators are fermionic.

```lean
def PhyslibColdAtoms.Mixtures.removeTwo.{u_3, u_4, u_5} {E : Type u_3} {ι : Type u_4} {κ : Type u_5}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : ι → Module.End ℂ E) (L : κ → Module.End ℂ E)
  (j : ι × κ) : Module.End ℂ E
```

Definition:

```lean
def removeTwo (A : ι → Module.End ℂ E) (L : κ → Module.End ℂ E)
    (j : ι × κ) : Module.End ℂ E := L j.2 * A j.1
```

### `PhyslibColdAtoms.Mixtures.block_mem`

A weighted sum of transitions preserves any common invariant subspace.

```lean
theorem PhyslibColdAtoms.Mixtures.block_mem.{u_3, u_4} {E : Type u_3} {ι : Type u_4} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [Fintype ι] (V : Matrix ι ι ℂ) {C A : ι → Module.End ℂ E}
  {S : Submodule ℂ E} {v : E} (h : ∀ (i j : ι), (C i) ((A j) v) ∈ S) :
  (PhyslibColdAtoms.Mixtures.block V C A) v ∈ S
```

Hypotheses:

- `h : ∀ (i j : ι), (C i) ((A j) v) ∈ S`

### `PhyslibColdAtoms.Mixtures.block_symmetric`

A Hermitian matrix of transitions gives a symmetric operator when the
creation and annihilation maps are adjoints on the common domain.

```lean
theorem PhyslibColdAtoms.Mixtures.block_symmetric.{u_3, u_4} {E : Type u_3} {ι : Type u_4}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] {V : Matrix ι ι ℂ} (hV : V.IsHermitian)
  {C A : ι → Module.End ℂ E} (h : ∀ (i : ι) (x y : E), inner ℂ ((C i) x) y = inner ℂ x ((A i) y)) :
  LinearMap.IsSymmetric (PhyslibColdAtoms.Mixtures.block V C A)
```

Hypotheses:

- `hV : V.IsHermitian`
- `h : ∀ (i : ι) (x y : E), inner ℂ ((C i) x) y = inner ℂ x ((A i) y)`

### `PhyslibColdAtoms.Mixtures.inner_createTwo`

Reversing the order of adjoints pairs creation and annihilation.

```lean
theorem PhyslibColdAtoms.Mixtures.inner_createTwo.{u_3, u_4, u_5} {E : Type u_3} {ι : Type u_4}
  {κ : Type u_5} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {C A : ι → Module.End ℂ E}
  {D L : κ → Module.End ℂ E} (h : ∀ (i : ι) (x y : E), inner ℂ ((C i) x) y = inner ℂ x ((A i) y))
  (g : ∀ (i : κ) (x y : E), inner ℂ ((D i) x) y = inner ℂ x ((L i) y)) (i : ι × κ) (x y : E) :
  inner ℂ ((PhyslibColdAtoms.Mixtures.createTwo C D i) x) y =
    inner ℂ x ((PhyslibColdAtoms.Mixtures.removeTwo A L i) y)
```

Hypotheses:

- `h : ∀ (i : ι) (x y : E), inner ℂ ((C i) x) y = inner ℂ x ((A i) y)`
- `g : ∀ (i : κ) (x y : E), inner ℂ ((D i) x) y = inner ℂ x ((L i) y)`

### `PhyslibColdAtoms.Mixtures.Coefficients`

One-body matrices and the three kinds of two-body matrix elements.
The last three matrices use ordered pairs of modes.

```lean
structure PhyslibColdAtoms.Mixtures.Coefficients.{u_3, u_4} (B : Type u_3) (F : Type u_4) : Type (max u_3 u_4)
```

Definition:

```lean
structure Coefficients (B F : Type*) where
  /-- One-body motion of the bosons. -/
  boson : Matrix B B ℂ
  /-- One-body motion of the fermions. -/
  fermion : Matrix F F ℂ
  /-- Two-boson scattering amplitudes. -/
  bb : Matrix (B × B) (B × B) ℂ
  /-- Scattering of a boson and a fermion. -/
  bf : Matrix (B × F) (B × F) ℂ
  /-- Two-fermion scattering amplitudes. -/
  ff : Matrix (F × F) (F × F) ℂ
```

### `PhyslibColdAtoms.Mixtures.Coefficients.Hermitian`

The condition on the input matrices for a closed system.

```lean
structure PhyslibColdAtoms.Mixtures.Coefficients.Hermitian.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) : Prop
```

Definition:

```lean
structure Hermitian : Prop where
  /-- Hermitian one-boson matrix. -/
  boson : V.boson.IsHermitian
  /-- Hermitian one-fermion matrix. -/
  fermion : V.fermion.IsHermitian
  /-- Hermitian two-boson matrix. -/
  bb : V.bb.IsHermitian
  /-- Hermitian Bose–Fermi matrix. -/
  bf : V.bf.IsHermitian
  /-- Hermitian two-fermion matrix. -/
  ff : V.ff.IsHermitian
```

### `PhyslibColdAtoms.Mixtures.Coefficients.hamiltonian`

The normal-ordered Hamiltonian on the algebraic Fock space.

```lean
def PhyslibColdAtoms.Mixtures.Coefficients.hamiltonian.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [LinearOrder F] (V : PhyslibColdAtoms.Mixtures.Coefficients B F) [Fintype F] :
  Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)
```

Definition:

```lean
def hamiltonian : Module.End ℂ (Fock B F) :=
  block V.boson Fock.raise Fock.lower +
  block V.fermion Fock.fill Fock.empty +
  block V.bb (createTwo Fock.raise Fock.raise) (removeTwo Fock.lower Fock.lower) +
  block V.bf (createTwo Fock.raise Fock.fill) (removeTwo Fock.lower Fock.empty) +
  block V.ff (createTwo Fock.fill Fock.fill) (removeTwo Fock.empty Fock.empty)
```

### `PhyslibColdAtoms.Mixtures.Coefficients.preserves`

No matrix element of the Hamiltonian takes an occupation vector out
of its sector, even if the coefficients are not Hermitian.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.preserves.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [DecidableEq B] [LinearOrder F] {n m : ℕ}
  {x : PhyslibQuantumMechanics.ManyParticles.Fock B F}
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) [Fintype F]
  (hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m) :
  V.hamiltonian x ∈ PhyslibColdAtoms.Mixtures.sector B F n m
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.Mixtures.sector B F n m`

### `PhyslibColdAtoms.Mixtures.Coefficients.symmetric`

The full ladder polynomial is symmetric before any restriction of
the domain.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.symmetric.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [DecidableEq B] [LinearOrder F] (V : PhyslibColdAtoms.Mixtures.Coefficients B F)
  [Fintype F] (hV : V.Hermitian) : LinearMap.IsSymmetric V.hamiltonian
```

Hypotheses:

- `hV : V.Hermitian`
