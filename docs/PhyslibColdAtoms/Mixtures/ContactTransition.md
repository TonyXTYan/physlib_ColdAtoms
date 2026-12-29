# Finite-time scattering in a Bose–Fermi mixture

Module `PhyslibColdAtoms.Mixtures.ContactTransition`, source [`PhyslibColdAtoms/Mixtures/ContactTransition.lean`](../../../PhyslibColdAtoms/Mixtures/ContactTransition.lean).

## Overview

Take a diagonal free Hamiltonian and switch on the mixed contact interaction.
The two occupation kets connected by an allowed transfer have a free energy
difference equal to the energy gained by the two moving particles. The squared
first-order amplitude has the squared sinc line shape at that detuning.
The error estimate uses the norm of the whole contact interaction on the
fixed-population sector, including couplings to all other configurations.

## Key results

* `free_ket` proves the free energy of an occupation ket.
* `energy_gap` cancels the contributions from all spectator particles.
* `transition_bound` gives the leading probability and its absolute error
  for the exact evolution at any nonnegative time.

## Hypotheses

The mode sets are finite. The free mode energies and the real coupling
are given and time independent. The box volume and Planck constant are
positive. Both species change mode, the two incoming particles are present
and the fermion destination is vacant. The result concerns a single
transition in a finite box. It makes no assumption of a continuum of energies.

### `PhyslibColdAtoms.Mixtures.Contact.free`

The free one-body Hamiltonian with the assigned energies in each species.

```lean
def PhyslibColdAtoms.Mixtures.Contact.free.{u_1, u_2} {B : Type u_1} {F : Type u_2} [DecidableEq B]
  [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ) : PhyslibColdAtoms.Mixtures.Coefficients B F
```

Definition:

```lean
def free : Coefficients B F :=
  ⟨Matrix.diagonal (fun p => (εB p : ℂ)), Matrix.diagonal (fun k => (εF k : ℂ)), 0, 0, 0⟩
```

### `PhyslibColdAtoms.Mixtures.Contact.free_hermitian`

Real one-body energies give Hermitian coefficient matrices.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.free_hermitian.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ) :
  (PhyslibColdAtoms.Mixtures.Contact.free εB εF).Hermitian
```

### `PhyslibColdAtoms.Mixtures.Contact.energy`

Sum of the one-particle energies, counted with the occupations in the ket.

```lean
def PhyslibColdAtoms.Mixtures.Contact.energy.{u_1, u_2} {B : Type u_1} {F : Type u_2} (εB : B → ℝ)
  (εF : F → ℝ) [Fintype B] (i : PhyslibQuantumMechanics.ManyParticles.Label B F) : ℝ
```

Definition:

```lean
def energy (i : Label B F) : ℝ :=
  (∑ p, εB p * i.2 p) + ∑ k ∈ i.1, εF k
```

### `PhyslibColdAtoms.Mixtures.Contact.energy_gap`

Every spectator's energy cancels from the gap between the two kets. The
fermion destination must be vacant after removal, which allows `k = l`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.energy_gap.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ) [Fintype B] {p : B} {k l : F}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (q : B) (hp : i.2 p ≠ 0) (hk : k ∈ i.1)
  (hl : l ∉ i.1.erase k) :
  PhyslibColdAtoms.Mixtures.Contact.energy εB εF
        (PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l) -
      PhyslibColdAtoms.Mixtures.Contact.energy εB εF i =
    εB q + εF l - (εB p + εF k)
```

Hypotheses:

- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1.erase k`

### `PhyslibColdAtoms.Mixtures.Contact.free_ket`

The occupation kets are eigenvectors of the full free Hamiltonian.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.free_ket.{u_1, u_2} {B : Type u_1} {F : Type u_2} [DecidableEq B]
  [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ) [Fintype B] [Fintype F]
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  (PhyslibColdAtoms.Mixtures.Contact.free εB εF).hamiltonian
      (PhyslibQuantumMechanics.ManyParticles.Fock.ket i) =
    ↑(PhyslibColdAtoms.Mixtures.Contact.energy εB εF i) •
      PhyslibQuantumMechanics.ManyParticles.Fock.ket i
```

### `PhyslibColdAtoms.Mixtures.Contact.incoming`

An occupation ket in the sector of its two total particle numbers.

```lean
def PhyslibColdAtoms.Mixtures.Contact.incoming.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) :
  ↥(PhyslibColdAtoms.Mixtures.sector B F (∑ b, i.2 b) i.1.card)
```

Definition:

```lean
def incoming (i : Label B F) : sector B F (∑ b, i.2 b) i.1.card :=
  ⟨Fock.ket i, ket_mem rfl rfl⟩
```

### `PhyslibColdAtoms.Mixtures.Contact.outgoing_mem`

The outgoing occupation ket belongs to the same sector as the incoming ket.
The transfer is assumed allowed, independently of the interaction strength.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.outgoing_mem.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] [Fintype B] {p q : B} {k l : F}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) :
  PhyslibQuantumMechanics.ManyParticles.Fock.ket
      (PhyslibQuantumMechanics.ManyParticles.Fock.collisionLabel i p q k l) ∈
    PhyslibColdAtoms.Mixtures.sector B F (∑ b, i.2 b) i.1.card
```

Hypotheses:

- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`

### `PhyslibColdAtoms.Mixtures.Contact.outgoing`

The outgoing occupation ket in the same sector as the incoming ket.

```lean
def PhyslibColdAtoms.Mixtures.Contact.outgoing.{u_1, u_2} {B : Type u_1} {F : Type u_2} [DecidableEq B]
  [LinearOrder F] [Fintype B] {p q : B} {k l : F}
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) : ↥(PhyslibColdAtoms.Mixtures.sector B F (∑ b, i.2 b) i.1.card)
```

Definition:

```lean
def outgoing (i : Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
    (hk : k ∈ i.1) (hl : l ∉ i.1) : sector B F (∑ b, i.2 b) i.1.card :=
  ⟨Fock.ket (Fock.collisionLabel i p q k l), outgoing_mem i hpq hp hk hl⟩
```

### `PhyslibColdAtoms.Mixtures.Contact.sector_eigen`

Restriction to the sector preserves the free eigenvalue of an occupation ket.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.sector_eigen.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ) [Fintype B] [Fintype F] {n m : ℕ}
  (x : ↥(PhyslibColdAtoms.Mixtures.sector B F n m))
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F)
  (hx : ↑x = PhyslibQuantumMechanics.ManyParticles.Fock.ket i) :
  ((PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector n m) x =
    ↑(PhyslibColdAtoms.Mixtures.Contact.energy εB εF i) • x
```

Hypotheses:

- `hx : ↑x = PhyslibQuantumMechanics.ManyParticles.Fock.ket i`

### `PhyslibColdAtoms.Mixtures.Contact.transition_bound`

**Finite-time contact scattering.** For an allowed occupation transfer the
squared first-order amplitude is `w (t/ħ)² sinc²(Δt/(2ħ))`, even at zero detuning.
The error estimate compares it to the exact transition probability on the whole
sector. It can be large when `t ‖V‖ / ħ` is large.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transition_bound.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ) [Fintype B] {p q : B} {k l : F}
  [Fintype F] {ι : Type u_3} [Fintype ι] [DecidableEq ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ)
  {Ω ħ t : ℝ} (hΩ : 0 < Ω) (hħ : 0 < ħ) (ht : 0 ≤ t)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
  (hk : k ∈ i.1) (hl : l ∉ i.1) :
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ b, i.2 b) i.1.card;
  have V := (PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).onSector (∑ b, i.2 b) i.1.card;
  have x := PhyslibColdAtoms.Mixtures.Contact.incoming i;
  have y := PhyslibColdAtoms.Mixtures.Contact.outgoing i hpq hp hk hl;
  have Δ := εB q + εF l - (εB p + εF k);
  have w := if P q + K l = P p + K k then (g / Ω) ^ 2 * ↑(i.2 p) * (1 + ↑(i.2 q)) else 0;
  have P₁ := PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability ħ t Δ w;
  have «δ» := (t * ‖V‖ / ħ) ^ 2 / 2;
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude ħ H₀ V x y t‖ ^ 2 = P₁ ∧
    |‖inner ℂ y ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t) x)‖ ^ 2 - P₁| ≤
      «δ» * (2 * √P₁ + «δ»)
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hħ : 0 < ħ`
- `ht : 0 ≤ t`
- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`
