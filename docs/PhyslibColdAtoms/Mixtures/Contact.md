# Contact scattering between a boson and a fermion in a periodic box

Module `PhyslibColdAtoms.Mixtures.Contact`, source [`PhyslibColdAtoms/Mixtures/Contact.lean`](../../../PhyslibColdAtoms/Mixtures/Contact.lean).

## Overview

Consider two occupation kets differing by the transfer of a boson from `p` to `q`
and a fermion from `k` to `l`. The occupations identify all four labels, so only
one term of the full Hamiltonian can contribute to the matrix element. A contact
interaction of strength `g` then gives the plane-wave matrix element `g / Ω` at
equal total momentum, together with the occupation factors and the fermionic sign.

## Key results

* `matrix_element` isolates the unique transition in the full one-body and two-body sum.
* `blocked` gives zero for a forbidden transfer before summing over the modes.
* `normSq_term` includes the occupation factors `n_p (1 + n_q) f_k (1 - f_l)`.
* `normSq_matrix` gives the squared matrix element for an allowed occupation change.
* `normSq_single` specialises the result to one particle of each kind.

## Hypotheses

The two sets of modes are finite. Integer vectors label the plane waves in a common
periodic box of positive volume. For an orthonormal plane-wave basis choose distinct
wave vectors within each species. The algebraic identities also hold if these labels
repeat. The real contact coupling is given. No continuum limit is taken.

### `PhyslibColdAtoms.Mixtures.Contact.unique_transfer`

A change in each species identifies the incoming and outgoing modes uniquely.
The original ket has both particles available and the new fermion mode is vacant.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.unique_transfer.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] {p q : B} {k l : F}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) {p' q' : B} {k' l' : F}
  (h :
    PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l =
      PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p' q' k' l') :
  (q', l') = (q, l) ∧ (p', k') = (p, k)
```

Hypotheses:

- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`
- `h : PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l = PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p' q' k' l'`

### `PhyslibColdAtoms.Mixtures.Contact.blocked`

A missing incoming atom or a filled, distinct fermion destination kills the
specified term. Other terms may still act on this ket.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.blocked.{u_1, u_2} {B : Type u_1} {F : Type u_2} [DecidableEq B]
  [LinearOrder F] {p : B} {k l : F} (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (q : B)
  (hkl : k ≠ l) (h : i.2 p = 0 ∨ k ∉ i.1 ∨ l ∈ i.1) (c : ℂ) :
  c •
      (PhyslibQuantumMechanics.ManyParticles.Fock.modes.collision p q k l)
        (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    0
```

Hypotheses:

- `hkl : k ≠ l`
- `h : i.2 p = 0 ∨ k ∉ i.1 ∨ l ∈ i.1`

### `PhyslibColdAtoms.Mixtures.Contact.matrix_element`

**One term survives in the full sum.** Between two kets with an allowed
change of mode in each species, all one-body and identical-particle terms vanish.
Exactly one entry of the mixed matrix can contribute. No symmetry is needed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.matrix_element.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} [Fintype B] [Fintype F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) :
  inner ℂ
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket
        (PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l))
      (V.hamiltonian (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)) =
    PhyslibQuantumMechanics.ManyParticles.CollisionTransition.matrixElement i p q k l
      (V.bf (q, l) (p, k))
```

Hypotheses:

- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`

### `PhyslibColdAtoms.Mixtures.Contact.instMeasureSpaceUnitAddCircle_physlibColdAtoms`

Use Haar measure of mass one on each coordinate of the unit torus.

```lean
def PhyslibColdAtoms.Mixtures.Contact.instMeasureSpaceUnitAddCircle_physlibColdAtoms :
  MeasureTheory.MeasureSpace UnitAddCircle
```

Definition:

```lean
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
```

### `PhyslibColdAtoms.Mixtures.Contact.interaction`

The full contact interaction between the two species. The four plane waves
are evaluated at a common position. Multiplication by the volume `Ω` converts
the unit-torus integral to the box integral. Each mixed pair occurs once.

```lean
def PhyslibColdAtoms.Mixtures.Contact.interaction.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g Ω : ℝ) :
  PhyslibColdAtoms.Mixtures.Coefficients B F
```

Definition:

```lean
def interaction (Ω : ℝ) : Coefficients B F :=
  ⟨0, 0, 0, Matrix.of (fun a b : B × F =>
    (g : ℂ) * ((Ω : ℂ) * ∫ x, conj (planeWave Ω (P a.1) x) *
      conj (planeWave Ω (K a.2) x) * (planeWave Ω (P b.1) x * planeWave Ω (K b.2) x))), 0⟩
```

### `PhyslibColdAtoms.Mixtures.Contact.coefficient`

The plane-wave overlap gives momentum conservation and a coupling `g / Ω`
for the allowed transfers. The particles belong to different species.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} [DecidableEq ι]
  (hΩ : 0 < Ω) (p q : B) (k l : F) :
  (PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).bf (q, l) (p, k) =
    if P q + K l = P p + K k then ↑(g / Ω) else 0
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Mixtures.Contact.hermitian`

The real contact coupling gives a Hermitian matrix.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.hermitian.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} [DecidableEq ι]
  (hΩ : 0 < Ω) : (PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).Hermitian
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Mixtures.Contact.normSq_term`

**All occupations, including blocked transfers.** The squared norm of one
summand contains the incoming occupations and the outgoing enhancement and
vacancy factors. A mismatch in total momentum gives zero independently of them.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.normSq_term.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} {ι : Type u_3} [Fintype ι] (P : B → ι → ℤ)
  (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} [DecidableEq ι] (hΩ : 0 < Ω)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hkl : k ≠ l) :
  ‖(PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).bf (q, l) (p, k) •
          (PhyslibQuantumMechanics.ManyParticles.Fock.modes.collision p q k l)
            (PhyslibQuantumMechanics.ManyParticles.Fock.ket i)‖ ^
      2 =
    if P q + K l = P p + K k then
      (g / Ω) ^ 2 *
        PhyslibQuantumMechanics.ManyParticles.MixedModes.collisionFactor (⇑i.2) i.1 p q k l
    else 0
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hpq : p ≠ q`
- `hkl : k ≠ l`

### `PhyslibColdAtoms.Mixtures.Contact.normSq_matrix`

**Squared matrix element of the full contact interaction.** The indicated
transfer must be allowed by the occupations, so that the final label describes
the transfer of two particles. The strength includes `n_p (1 + n_q)`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.normSq_matrix.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} [Fintype B] [Fintype F] {ι : Type u_3}
  [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} [DecidableEq ι] (hΩ : 0 < Ω)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) :
  ‖inner ℂ
          (PhyslibQuantumMechanics.ManyParticles.Fock.ket
            (PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l))
          ((PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).hamiltonian
            (PhyslibQuantumMechanics.ManyParticles.Fock.ket i))‖ ^
      2 =
    if P q + K l = P p + K k then (g / Ω) ^ 2 * ↑(i.2 p) * (1 + ↑(i.2 q)) else 0
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`

### `PhyslibColdAtoms.Mixtures.Contact.normSq_single`

One boson and one fermion change modes. This is the two-body matrix
element of the same Hamiltonian that acts on arbitrary populations.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.normSq_single.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} [Fintype B] [Fintype F] {ι : Type u_3}
  [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} [DecidableEq ι] (hΩ : 0 < Ω)
  (hpq : p ≠ q) (hkl : k ≠ l) :
  ‖inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({l}, Finsupp.single q 1))
          ((PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).hamiltonian
            (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({k}, Finsupp.single p 1)))‖ ^
      2 =
    if P q + K l = P p + K k then (g / Ω) ^ 2 else 0
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hpq : p ≠ q`
- `hkl : k ≠ l`

### `PhyslibColdAtoms.Mixtures.Contact.normSq_single_of_conserves`

For a momentum-conserving transfer of one particle of each species the
squared matrix element is `(g / Ω)²`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.normSq_single_of_conserves.{u_1, u_2, u_3} {B : Type u_1}
  {F : Type u_2} [DecidableEq B] [LinearOrder F] {p q : B} {k l : F} [Fintype B] [Fintype F]
  {ι : Type u_3} [Fintype ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} [DecidableEq ι]
  (hΩ : 0 < Ω) (hpq : p ≠ q) (hkl : k ≠ l) (hm : P q + K l = P p + K k) :
  ‖inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({l}, Finsupp.single q 1))
          ((PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).hamiltonian
            (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({k}, Finsupp.single p 1)))‖ ^
      2 =
    (g / Ω) ^ 2
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hpq : p ≠ q`
- `hkl : k ≠ l`
- `hm : P q + K l = P p + K k`

### `PhyslibColdAtoms.Mixtures.Contact.exchange_example`

In a one-dimensional box, a boson and fermion can exchange wave vectors
zero and one. At `g = 3` and `Ω = 2` the squared matrix element is `9/4`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exchange_example :
  have momenta := fun a x => ↑↑a;
  have V := PhyslibColdAtoms.Mixtures.Contact.interaction momenta momenta 3 2;
  ‖inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({0}, Finsupp.single 1 1))
          (V.hamiltonian
            (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({1}, Finsupp.single 0 1)))‖ ^
      2 =
    9 / 4
```
