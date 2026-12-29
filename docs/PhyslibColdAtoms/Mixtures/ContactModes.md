# Free energy modes excited by a contact interaction

Module `PhyslibColdAtoms.Mixtures.ContactModes`, source [`PhyslibColdAtoms/Mixtures/ContactModes.lean`](../../../PhyslibColdAtoms/Mixtures/ContactModes.lean).

## Overview

For one incident pair, each transfer adds a lattice vector to the momentum
label of one atom and subtracts it from that of the other. The contact
interaction produces an equal amplitude in every such mode. The kinetic
energy of the centre of mass stays fixed, so each mode's energy gap is
the change in relative kinetic energy.

These orthonormal modes have the same total momentum. The interaction
restricted to their span has rank at most one. Each matrix element is
g/L³, so a second application sends every component of the first sum to
the same vector. The phases accumulated between the two applications
can therefore be added as complex amplitudes before taking a norm.

## Key results

* `transferGap_eq` identifies the relative energy gap with the change in
  the sum of the two one-particle energies.
* `contact_modes_rankOne` gives orthonormal free modes on whose span
  the interaction has constant matrix elements.
* `contact_modes_common` gives the common vector after a second interaction
  and computes its norm.
* `contact_modes` decomposes the perturbed state in the original sector
  and gives the energy and second interaction norm of each component.

## Hypotheses

The two masses and box side are positive. There is one atom of each
species, with diagonal free energies and real contact coupling. The
transfer set is finite. The incident mode is counted exactly once,
and several modes may have the same energy.

### `PhyslibColdAtoms.Mixtures.Contact.transferGap`

Change in relative kinetic energy for a transfer of q lattice steps
at wave-vector spacing h, with incoming relative wave vector K.

```lean
def PhyslibColdAtoms.Mixtures.Contact.transferGap (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3)
  (h : ℝ) (q : Fin 3 → ℤ) : ℝ
```

Definition:

```lean
def transferGap (μ : ℝ) (K : Space3) (h : ℝ) (q : Fin 3 → ℤ) : ℝ :=
  kinetic μ ‖K + BoxSum.point h q‖ - kinetic μ ‖K‖
```

### `PhyslibColdAtoms.Mixtures.Contact.transferGap_zero`

The incident mode has zero energy gap.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transferGap_zero (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3)
  (h : ℝ) : PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h 0 = 0
```

### `PhyslibColdAtoms.Mixtures.Contact.transferGap_eq`

**Energy of a transfer.** The relative energy gap equals the total
change in the kinetic energies of the two atoms, including at q = 0.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transferGap_eq {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (p i q : Fin 3 → ℤ) :
  PhyslibColdAtoms.Mixtures.Contact.transferGap (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L) q =
    PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L (p + q) +
        PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L (i - q) -
      (PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L p +
        PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L i)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.contact_modes_rankOne`

**Contact interaction on the orthonormal transfer modes.** The
incident ket and each mode have the same image under V, namely g/L³
times the sum of these modes. The norm of this vector is √d |g/L³|,
where d counts the incident mode once.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.contact_modes_rankOne {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  let A := insert 0 S;
  have P := fun j => p + PhyslibColdAtoms.Mixtures.Contact.labelAt S j;
  have K := fun j => i - PhyslibColdAtoms.Mixtures.Contact.labelAt S j;
  have a := A.equivFin ⟨0, ⋯⟩;
  have n := ({a}, Finsupp.single a 1);
  have εB := fun j => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L (P j);
  have εF := fun j => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L (K j);
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ j, n.2 j) n.1.card;
  have V :=
    (PhyslibColdAtoms.Mixtures.Contact.interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card;
  have x := PhyslibColdAtoms.Mixtures.Contact.incoming n;
  have e := PhyslibColdAtoms.Mixtures.Contact.energy εB εF n;
  ∃ w,
    Orthonormal ℂ w ∧
      (∀ (q : ↥A),
          H₀ (w q) =
            ↑(e +
                  PhyslibColdAtoms.Mixtures.Contact.transferGap
                    (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
                    (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L)
                    ↑q) •
              w q) ∧
        V x = ↑(g / L ^ 3) • ∑ q, w q ∧ (∀ (q : ↥A), V (w q) = V x) ∧ ‖V x‖ = √↑A.card * |g / L ^ 3|
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.contact_modes_common`

**Common image of the excited modes.** Write Vx as a sum of free
eigenvectors indexed by transfer. Applying V to each summand gives the
same vector, of norm √d (g/L³)², where d counts the labels including zero.
The eigenvalues may coincide.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.contact_modes_common {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  let A := insert 0 S;
  have P := fun j => p + PhyslibColdAtoms.Mixtures.Contact.labelAt S j;
  have K := fun j => i - PhyslibColdAtoms.Mixtures.Contact.labelAt S j;
  have a := A.equivFin ⟨0, ⋯⟩;
  have n := ({a}, Finsupp.single a 1);
  have εB := fun j => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L (P j);
  have εF := fun j => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L (K j);
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ j, n.2 j) n.1.card;
  have V :=
    (PhyslibColdAtoms.Mixtures.Contact.interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card;
  have x := PhyslibColdAtoms.Mixtures.Contact.incoming n;
  have e := PhyslibColdAtoms.Mixtures.Contact.energy εB εF n;
  ∃ w z,
    V x = ∑ q, w q ∧
      (∀ (q : ↥A),
          H₀ (w q) =
            ↑(e +
                  PhyslibColdAtoms.Mixtures.Contact.transferGap
                    (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
                    (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L)
                    ↑q) •
              w q) ∧
        (∀ (q : ↥A), V (w q) = z) ∧ ‖z‖ = √↑A.card * (g / L ^ 3) ^ 2
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.contact_modes`

**Free modes in the interaction applied to one incident ket.** Each
component has the free energy of the incoming pair plus its transfer gap.
Applying the interaction to any one component gives norm √d (g/L³)²,
where d counts all the transfer labels including zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.contact_modes {m₁ m₂ L : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  let A := insert 0 S;
  have P := fun j => p + PhyslibColdAtoms.Mixtures.Contact.labelAt S j;
  have K := fun j => i - PhyslibColdAtoms.Mixtures.Contact.labelAt S j;
  have a := A.equivFin ⟨0, ⋯⟩;
  have n := ({a}, Finsupp.single a 1);
  have εB := fun j => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₁ L (P j);
  have εF := fun j => PhyslibColdAtoms.Mixtures.Contact.boxEnergy m₂ L (K j);
  have H₀ := (PhyslibColdAtoms.Mixtures.Contact.free εB εF).onSector (∑ j, n.2 j) n.1.card;
  have V :=
    (PhyslibColdAtoms.Mixtures.Contact.interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card;
  have x := PhyslibColdAtoms.Mixtures.Contact.incoming n;
  have e := PhyslibColdAtoms.Mixtures.Contact.energy εB εF n;
  ∃ w,
    V x = ∑ q, w q ∧
      (∀ (q : ↥A),
          H₀ (w q) =
            ↑(e +
                  PhyslibColdAtoms.Mixtures.Contact.transferGap
                    (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
                    (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L)
                    ↑q) •
              w q) ∧
        ∀ (q : ↥A), ‖V (w q)‖ = √↑A.card * (g / L ^ 3) ^ 2
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
