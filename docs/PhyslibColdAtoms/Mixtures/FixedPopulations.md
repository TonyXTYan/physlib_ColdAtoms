# Unitary evolution of a mixture at fixed particle numbers

Module `PhyslibColdAtoms.Mixtures.FixedPopulations`, source [`PhyslibColdAtoms/Mixtures/FixedPopulations.lean`](../../../PhyslibColdAtoms/Mixtures/FixedPopulations.lean).

## Overview

A finite set of modes can still hold arbitrarily many bosons. On a subspace
with fixed particle numbers the Hamiltonian becomes a finite-dimensional
operator. Its exponential solves the Schrödinger equation with the original
creation and annihilation operators. Uniqueness follows on the full space
of finite linear combinations of kets by comparing two solutions there.

## Key results

* `onSector_apply` identifies the restricted Hamiltonian with the original
  ladder polynomial on every vector in the sector.
* `unitary_evolution` and `energy_const` give unitarity and conservation of energy.
* `existsUnique_wave` gives existence and uniqueness in algebraic Fock space.
* `populations_const` shows that every solution with the given initial state
  retains the two sharp particle numbers at every real time.
* `density_phase` evaluates an example in which every boson interacts equally
  with every fermion.

## Hypotheses

The two sets of modes are finite and the one-body and two-body matrices
are time-independent and Hermitian. They include boson–boson, boson–fermion
and fermion–fermion collisions. The Schrödinger equation requires `ħ ≠ 0`.
No limit in the number of modes or extension of the unbounded operators to
the Hilbert space completion is assumed or proved.

### `PhyslibColdAtoms.Mixtures.Coefficients.onSector`

Restrict the full Hamiltonian to an invariant sector. The restriction is
continuous because the sector has finite dimension.

```lean
def PhyslibColdAtoms.Mixtures.Coefficients.onSector.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [Fintype F] [DecidableEq B] [LinearOrder F] (V : PhyslibColdAtoms.Mixtures.Coefficients B F)
  (n m : ℕ) :
  ↥(PhyslibColdAtoms.Mixtures.sector B F n m) →L[ℂ] ↥(PhyslibColdAtoms.Mixtures.sector B F n m)
```

Definition:

```lean
def onSector (n m : ℕ) : sector B F n m →L[ℂ] sector B F n m :=
  LinearMap.toContinuousLinearMap (V.hamiltonian.restrict fun _ hx => V.preserves hx)
```

### `PhyslibColdAtoms.Mixtures.Coefficients.onSector_apply`

The action in Fock space is unchanged by restricting the domain.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.onSector_apply.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ}
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) : ↑((V.onSector n m) v) = V.hamiltonian ↑v
```

### `PhyslibColdAtoms.Mixtures.Coefficients.selfAdjoint`

On the sector the symmetric Hamiltonian is a bounded self-adjoint operator.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.selfAdjoint.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) (hV : V.Hermitian) (n m : ℕ) :
  IsSelfAdjoint (V.onSector n m)
```

Hypotheses:

- `hV : V.Hermitian`

### `PhyslibColdAtoms.Mixtures.Coefficients.unitary_evolution`

The propagator is unitary for all times.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.unitary_evolution.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) (hV : V.Hermitian) (n m : ℕ) (ħ t : ℝ) :
  PhyslibQuantumMechanics.Dynamics.evol ħ (V.onSector n m) t ∈
    unitary
      (↥(PhyslibColdAtoms.Mixtures.sector B F n m) →L[ℂ]
        ↥(PhyslibColdAtoms.Mixtures.sector B F n m))
```

Hypotheses:

- `hV : V.Hermitian`

### `PhyslibColdAtoms.Mixtures.Coefficients.wave`

Sector evolution viewed in the full algebraic Fock space.

```lean
def PhyslibColdAtoms.Mixtures.Coefficients.wave.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [Fintype F] [DecidableEq B] [LinearOrder F] (V : PhyslibColdAtoms.Mixtures.Coefficients B F)
  {n m : ℕ} (ħ : ℝ) (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) (t : ℝ) :
  PhyslibQuantumMechanics.ManyParticles.Fock B F
```

Definition:

```lean
def wave (ħ : ℝ) (v : sector B F n m) (t : ℝ) : Fock B F :=
  evol ħ (V.onSector n m) t v
```

### `PhyslibColdAtoms.Mixtures.Coefficients.wave_zero`

The wave starts at the given vector.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.wave_zero.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ} (ħ : ℝ)
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) : V.wave ħ v 0 = ↑v
```

### `PhyslibColdAtoms.Mixtures.Coefficients.norm_wave`

Norm conservation in the Fock inner product.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.norm_wave.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ} (hV : V.Hermitian) (ħ : ℝ)
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) (t : ℝ) : ‖V.wave ħ v t‖ = ‖v‖
```

Hypotheses:

- `hV : V.Hermitian`

### `PhyslibColdAtoms.Mixtures.Coefficients.energy_const`

The mean energy of a unit vector, or the unnormalised quadratic form of
any vector, is constant for the full Hamiltonian.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.energy_const.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ} (hV : V.Hermitian) (ħ : ℝ)
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) (t : ℝ) :
  inner ℂ (V.wave ħ v t) (V.hamiltonian (V.wave ħ v t)) = inner ℂ (↑v) (V.hamiltonian ↑v)
```

Hypotheses:

- `hV : V.Hermitian`

### `PhyslibColdAtoms.Mixtures.Coefficients.Solves`

The time-dependent Schrödinger equation `i ħ ψ' = H ψ` in algebraic Fock
space. This condition places no restriction on the support of the solution
apart from finiteness at each time.

```lean
def PhyslibColdAtoms.Mixtures.Coefficients.Solves.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [Fintype F] [LinearOrder F] (V : PhyslibColdAtoms.Mixtures.Coefficients B F) (ħ : ℝ)
  (ψ : ℝ → PhyslibQuantumMechanics.ManyParticles.Fock B F) : Prop
```

Definition:

```lean
def Solves (ħ : ℝ) (ψ : ℝ → Fock B F) : Prop :=
  ∀ t, ∃ w : Fock B F, HasDerivAt ψ w t ∧ (Complex.I * ħ) • w = V.hamiltonian (ψ t)
```

### `PhyslibColdAtoms.Mixtures.Coefficients.wave_solves`

There is no residual term in Fock space. The derivative of the sector
solution satisfies the original Schrödinger equation there.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.wave_solves.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ} {ħ : ℝ} (hħ : ħ ≠ 0)
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) : V.Solves ħ (V.wave ħ v)
```

Hypotheses:

- `hħ : ħ ≠ 0`

### `PhyslibColdAtoms.Mixtures.Coefficients.unique`

Two differentiable solutions with the same initial vector agree even if
neither is assumed to have constant populations. Symmetry on algebraic Fock
space suffices for this argument.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.unique.{u_1, u_2} {B : Type u_1} {F : Type u_2} [Fintype B]
  [Fintype F] [DecidableEq B] [LinearOrder F] (V : PhyslibColdAtoms.Mixtures.Coefficients B F)
  {ħ : ℝ} (hV : V.Hermitian) (hħ : ħ ≠ 0) {ψ φ : ℝ → PhyslibQuantumMechanics.ManyParticles.Fock B F}
  (hψ : V.Solves ħ ψ) (hφ : V.Solves ħ φ) (h0 : ψ 0 = φ 0) : ψ = φ
```

Hypotheses:

- `hV : V.Hermitian`
- `hħ : ħ ≠ 0`
- `hψ : V.Solves ħ ψ`
- `hφ : V.Solves ħ φ`
- `h0 : ψ 0 = φ 0`

### `PhyslibColdAtoms.Mixtures.Coefficients.existsUnique_wave`

For every initial state in the sector there is exactly one solution of
the full equation among differentiable algebraic Fock-space curves.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.existsUnique_wave.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ} {ħ : ℝ} (hV : V.Hermitian) (hħ : ħ ≠ 0)
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) : ∃! ψ, ψ 0 = ↑v ∧ V.Solves ħ ψ
```

Hypotheses:

- `hV : V.Hermitian`
- `hħ : ħ ≠ 0`

### `PhyslibColdAtoms.Mixtures.Coefficients.populations_const`

Sharp particle numbers are conserved by every solution, including
solutions specified only by the full equation and the two initial numbers.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.populations_const.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : PhyslibColdAtoms.Mixtures.Coefficients B F) {n m : ℕ} {ħ : ℝ} (hV : V.Hermitian) (hħ : ħ ≠ 0)
  {ψ : ℝ → PhyslibQuantumMechanics.ManyParticles.Fock B F} (hψ : V.Solves ħ ψ)
  (hb : (PhyslibColdAtoms.Mixtures.bosonNumber B F) (ψ 0) = ↑n • ψ 0)
  (hf : (PhyslibColdAtoms.Mixtures.fermionNumber B F) (ψ 0) = ↑m • ψ 0) (t : ℝ) :
  (PhyslibColdAtoms.Mixtures.bosonNumber B F) (ψ t) = ↑n • ψ t ∧
    (PhyslibColdAtoms.Mixtures.fermionNumber B F) (ψ t) = ↑m • ψ t
```

Hypotheses:

- `hV : V.Hermitian`
- `hħ : ħ ≠ 0`
- `hψ : V.Solves ħ ψ`
- `hb : (PhyslibColdAtoms.Mixtures.bosonNumber B F) (ψ 0) = ↑n • ψ 0`
- `hf : (PhyslibColdAtoms.Mixtures.fermionNumber B F) (ψ 0) = ↑m • ψ 0`

### `PhyslibColdAtoms.Mixtures.Coefficients.density`

A unit energy for each boson–fermion pair, independent of both modes.
There are no other terms in this example.

```lean
def PhyslibColdAtoms.Mixtures.Coefficients.density.{u_3, u_4} (B : Type u_3) (F : Type u_4)
  [DecidableEq B] [DecidableEq F] : PhyslibColdAtoms.Mixtures.Coefficients B F
```

Definition:

```lean
def density (B F : Type*) [DecidableEq B] [DecidableEq F] : Coefficients B F :=
  ⟨0, 0, 0, 1, 0⟩
```

### `PhyslibColdAtoms.Mixtures.Coefficients.density_hermitian`

The diagonal interaction satisfies all five Hermiticity conditions.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.density_hermitian.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [DecidableEq B] [LinearOrder F] : (PhyslibColdAtoms.Mixtures.Coefficients.density B F).Hermitian
```

### `PhyslibColdAtoms.Mixtures.Coefficients.density_eq`

The mixed term with the identity matrix is exactly the product of the
two total number operators. This identity holds before taking a sector.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.density_eq.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F] :
  (PhyslibColdAtoms.Mixtures.Coefficients.density B F).hamiltonian =
    PhyslibColdAtoms.Mixtures.bosonNumber B F * PhyslibColdAtoms.Mixtures.fermionNumber B F
```

### `PhyslibColdAtoms.Mixtures.Coefficients.density_phase`

The interaction gives a common phase with energy `n m` on the entire
sector, including superpositions of different occupations.

```lean
theorem PhyslibColdAtoms.Mixtures.Coefficients.density_phase.{u_1, u_2} {B : Type u_1} {F : Type u_2}
  [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F] {n m : ℕ} (ħ : ℝ)
  (v : ↥(PhyslibColdAtoms.Mixtures.sector B F n m)) (t : ℝ) :
  (PhyslibColdAtoms.Mixtures.Coefficients.density B F).wave ħ v t =
    Complex.exp (-(Complex.I * ↑(↑n * ↑m) / ↑ħ) * ↑t) • ↑v
```
