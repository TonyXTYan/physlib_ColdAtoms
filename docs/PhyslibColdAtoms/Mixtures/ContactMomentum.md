# Exact momentum conservation for contact scattering

Module `PhyslibColdAtoms.Mixtures.ContactMomentum`, source [`PhyslibColdAtoms/Mixtures/ContactMomentum.lean`](../../../PhyslibColdAtoms/Mixtures/ContactMomentum.lean).

## Overview

The plane-wave integral permits only transfers with equal incoming and outgoing
total momentum. Each such term commutes with every component of total momentum.
On the finite sector this commutation passes to the exponential, so the selection
rule holds through any number of collisions.

## Key results

* `momentum_commutes` gives conservation of each component under the full evolution.
* `forbidden` proves that a transfer with the wrong total momentum has exactly zero
  amplitude at every time.

## Hypotheses

Both species have finitely many modes in a periodic box of positive volume.
The free energies are diagonal in the plane-wave basis and the only interaction
is the mixed contact term with a real constant coupling. The momentum components
are given in units of the reciprocal lattice times the reduced Planck constant.

### `PhyslibColdAtoms.Mixtures.Contact.momentum`

Component `a` of total momentum in reciprocal lattice units, summed over all atoms.

```lean
def PhyslibColdAtoms.Mixtures.Contact.momentum.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [DecidableEq B] [LinearOrder F] (P : B → ι → ℤ) (K : F → ι → ℤ) (a : ι) :
  PhyslibColdAtoms.Mixtures.Coefficients B F
```

Definition:

```lean
def momentum (a : ι) : Coefficients B F :=
  free (fun b => (P b a : ℝ)) (fun f => (K f a : ℝ))
```

### `PhyslibColdAtoms.Mixtures.Contact.momentum_commutes`

**Momentum conservation at every time.** A diagonal free term together
with the mixed contact interaction preserves every momentum component.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.momentum_commutes.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ)
  [Fintype ι] [DecidableEq ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (a : ι)
  (n m : ℕ) (ħ t : ℝ) :
  Commute ((PhyslibColdAtoms.Mixtures.Contact.momentum P K a).onSector n m)
    (PhyslibQuantumMechanics.Dynamics.evol ħ
      ((PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector n m +
        (PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).onSector n m)
      t)
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Mixtures.Contact.forbidden`

**A transfer with unequal total momenta has zero exact amplitude.**
This holds for every strength and duration, even when perturbation theory
gives a large error bound. The occupation change itself must be allowed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.forbidden.{u_1, u_2, u_3} {B : Type u_1} {F : Type u_2}
  {ι : Type u_3} [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ)
  [Fintype ι] [DecidableEq ι] (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (ħ t : ℝ)
  (i : PhyslibQuantumMechanics.ManyParticles.Label B F) {p q : B} {k l : F} (hpq : p ≠ q)
  (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1) (hne : P q + K l ≠ P p + K k) :
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ b, i.2 b) i.1.card;
  have V := (PhyslibColdAtoms.Mixtures.Contact.interaction P K g Ω).onSector (∑ b, i.2 b) i.1.card;
  inner ℂ (PhyslibColdAtoms.Mixtures.Contact.outgoing i hpq hp hk hl)
      ((PhyslibQuantumMechanics.Dynamics.evol ħ (H₀ + V) t)
        (PhyslibColdAtoms.Mixtures.Contact.incoming i)) =
    0
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hpq : p ≠ q`
- `hp : i.2 p ≠ 0`
- `hk : k ∈ i.1`
- `hl : l ∉ i.1`
- `hne : P q + K l ≠ P p + K k`
