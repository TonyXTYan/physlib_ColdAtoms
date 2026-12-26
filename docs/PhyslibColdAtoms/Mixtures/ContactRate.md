# From the periodic contact Hamiltonian to the collision rate

Module `PhyslibColdAtoms.Mixtures.ContactRate`, source [`PhyslibColdAtoms/Mixtures/ContactRate.lean`](../../../PhyslibColdAtoms/Mixtures/ContactRate.lean).

## Overview

In a cubic periodic box of side L, a label p carries momentum 2πħp/L. For an
allowed transfer, cancellation of the centre-of-mass energy leaves exactly the
relative detuning. The leading transition probability computed with the finite
Hamiltonian therefore agrees at each such grid point with the integrand used
to calculate the continuum rate. The matrix element has constant magnitude for
all these transfers, so the same value can be used over the outgoing sphere.

## Key results

* `relative_gap` cancels the centre-of-mass energy at fixed total momentum.
* `mode_probability` identifies the outgoing integrand with a finite-sector
  first-order probability.
* `tendsto_matrix_rate` gives 4πa² times the relative speed divided by L³,
  using the full mixed matrix element and the velocities of the incident modes.

## Hypotheses

The masses and side length are positive. Both particles change mode, the final
modes are empty and total momentum is conserved. Plane waves within each species
are labelled by distinct integer vectors in the physical basis. The identities
also hold for repeated labels. The continuum rate uses the measure L³ d³k/(2π)³
and the contact coupling at scattering length a. The mode identity is exact
for the leading probability at fixed time. Summing discrete modes and taking a
large-box limit are separate steps.

### `PhyslibColdAtoms.Mixtures.Contact.velocity`

Velocity of a single plane wave in a cubic box.

```lean
def PhyslibColdAtoms.Mixtures.Contact.velocity (m L : ℝ) (p : Fin 3 → ℤ) :
  PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def velocity (m L : ℝ) (p : Fin 3 → ℤ) : Space3 :=
  WithLp.toLp 2 fun d => (2 * π * ℏ / L) * p d / m
```

### `PhyslibColdAtoms.Mixtures.Contact.boxEnergy`

Kinetic energy of one plane wave.

```lean
def PhyslibColdAtoms.Mixtures.Contact.boxEnergy (m L : ℝ) (p : Fin 3 → ℤ) : ℝ
```

Definition:

```lean
def boxEnergy (m L : ℝ) (p : Fin 3 → ℤ) : ℝ :=
  m / 2 * ‖velocity m L p‖ ^ 2
```

### `PhyslibColdAtoms.Mixtures.Contact.relative`

Relative wave number of a pair in the box.

```lean
def PhyslibColdAtoms.Mixtures.Contact.relative (m₁ m₂ L : ℝ) (p i : Fin 3 → ℤ) : ℝ
```

Definition:

```lean
def relative (m₁ m₂ L : ℝ) (p i : Fin 3 → ℤ) : ℝ :=
  RelativeStates.incoming (reducedMass m₁ m₂) (velocity m₁ L p) (velocity m₂ L i)
```

### `PhyslibColdAtoms.Mixtures.Contact.speed_relative`

Read off the relative speed from the incoming labels.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.speed_relative {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (L : ℝ)
  (p i : Fin 3 → ℤ) :
  PhyslibColdAtoms.Scattering.RelativeStates.speed (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L p i) =
    ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
        PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Mixtures.Contact.relative_gap`

**The two energy gaps agree.** Only the relative kinetic energy changes.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.relative_gap {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (L : ℝ)
  {p q i j : Fin 3 → ℤ} (hm : q + j = p + i) :
  PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L q +
        PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L j -
      (PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L p +
        PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L i) =
    PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
        (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L q j) -
      PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
        (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L p i)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hm : q + j = p + i`

### `PhyslibColdAtoms.Mixtures.Contact.mode_probability`

**The integrand on the grid.** Other occupied modes may be present.
One boson and one fermion move into empty modes, preserving total momentum.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.mode_probability.{u_1, u_2} {m₁ m₂ L : ℝ} {B : Type u_1}
  {F : Type u_2} [Fintype B] [DecidableEq B] [Fintype F] [LinearOrder F] (P : B → Fin 3 → ℤ)
  (K : F → Fin 3 → ℤ) {p q : B} {i j : F} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {t : ℝ}
  (ht : 0 ≤ t) (n : PhyslibQuantumMechanics.ManyParticles.Label B F) (hpq : p ≠ q) (hp : n.2 p = 1)
  (hq : n.2 q = 0) (hi : i ∈ n.1) (hj : j ∉ n.1) (hm : P q + K j = P p + K i) :
  have εB := fun b => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L (P b);
  have εF := fun f => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L (K f);
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ b, n.2 b) n.1.card;
  have V :=
    (PhyslibColdAtoms.Mixtures.Contact.interaction P K g (L ^ 3)).onSector (∑ b, n.2 b) n.1.card;
  have x := PhyslibColdAtoms.Mixtures.Contact.incoming n;
  have y := PhyslibColdAtoms.Mixtures.Contact.outgoing n hpq ⋯ hi hj;
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have E₀ :=
    PhyslibColdAtoms.Bogoliubov.kinetic μ
      (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L (P p) (K i));
  ‖PhyslibQuantumMechanics.Dynamics.Transitions.firstAmplitude (↑Constants.ℏ) H₀ V x y t‖ ^ 2 =
    PhyslibColdAtoms.Scattering.RelativeStates.modeProbability μ E₀ (fun x => ↑(g / L ^ 3)) t
      (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L (P q) (K j))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`
- `hpq : p ≠ q`
- `hp : n.2 p = 1`
- `hq : n.2 q = 0`
- `hi : i ∈ n.1`
- `hj : j ∉ n.1`
- `hm : P q + K j = P p + K i`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_matrix_rate`

**The contact matrix element in the continuum rate.** Use the value for any
momentum-conserving transfer of a single pair. The incoming speed is fixed by
the two initial mode labels.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_matrix_rate.{u_1, u_2} {m₁ m₂ L : ℝ} {B : Type u_1}
  {F : Type u_2} [Fintype B] [DecidableEq B] [Fintype F] [LinearOrder F] (P : B → Fin 3 → ℤ)
  (K : F → Fin 3 → ℤ) {p q : B} {i j : F} (hpq : p ≠ q) (hij : i ≠ j) (hm : P q + K j = P p + K i)
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) :
  have V :=
    PhyslibColdAtoms.Mixtures.Contact.interaction P K
      (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a) (L ^ 3);
  have z :=
    inner ℂ (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({j}, Finsupp.single q 1))
      (V.hamiltonian (PhyslibQuantumMechanics.ManyParticles.Fock.ket ({i}, Finsupp.single p 1)));
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have E₀ :=
    PhyslibColdAtoms.Bogoliubov.kinetic μ
      (PhyslibColdAtoms.Mixtures.Contact.relative m₁ m₂ L (P p) (K i));
  Filter.Tendsto (PhyslibColdAtoms.Scattering.RelativeStates.rate μ (L ^ 3) E₀ fun x => z)
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
          ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L (P p) -
              PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L (K i)‖ /
        L ^ 3))
```

Hypotheses:

- `hpq : p ≠ q`
- `hij : i ≠ j`
- `hm : P q + K j = P p + K i`
- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
