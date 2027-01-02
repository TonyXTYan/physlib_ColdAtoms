# A coherent error estimate for a contact pair

Module `PhyslibColdAtoms.Mixtures.CoherentRemainder`, source [`PhyslibColdAtoms/Mixtures/CoherentRemainder.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentRemainder.lean).

## Overview

Let d count the distinct transfers, including the incident site once.
For the one-pair contact interaction each of the d components after
the first interaction has the same image under a second application.
This common vector has norm √d (g/L³)². The full residual at each time
is therefore controlled by a single complex sum over the transfers.

The error after the first Dyson correction is bounded by the product
of t/ħ, the mean norm of this sum and the norm of the common vector.
At positive time with nonzero coupling, a single nonzero gap suffices
for a strict improvement over separate phase bounds. This comparison
also applies when the mode with zero transfer is omitted from the list
of observed transitions.

## Key results

* `pairStateError_le_coherent` bounds the error of the state.
* `coherentRemainder_le_phase` and `coherentRemainder_lt_phase_iff`
  compare the two bounds for any finite set of labels.
* `coherentCost_lt_of_covers` gives strict improvement for sets
  covering at least the first lattice step.
* `coefficient_coherent_error_le` transfers the estimate to the rate.
* `coherentCost_factor` separates the site count and the coherent weight.

## Hypotheses

One atom of each species occupies a plane wave in a periodic box with
positive masses and side L, free kinetic energies and real contact
coupling g. The state bound takes nonnegative time. The scaled rate
uses positive time and nonzero coupling scale ε. A smaller upper bound
does not establish a lower bound on the error of the approximation.

### `PhyslibColdAtoms.Mixtures.Contact.coherentRemainder`

Error bound retaining interference between transfers. The incident
label is included in the sum even if S omits zero.

```lean
def PhyslibColdAtoms.Mixtures.Contact.coherentRemainder (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def coherentRemainder (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let A := insert (0 : Fin 3 → ℤ) S
  t / ℏ * (coherentWeight (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
    (2 * π / L) t A * (√(A.card : ℝ) * (g / L ^ 3) ^ 2))
```

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError_le_coherent`

**Coherent bound on the whole state.** All intermediate transfers
return to the same vector under the second contact interaction.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairStateError_le_coherent {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L g t p i S ≤
    PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentRemainder_le_phase`

The comparison holds at all nonnegative times, including zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentRemainder_le_phase {t : ℝ} (m₁ m₂ L g : ℝ) (ht : 0 ≤ t)
  (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentRemainder_lt_phase_iff`

**Strict improvement at every positive time.** Only the case where
all retained transfers are resonant gives equality for nonzero g.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentRemainder_lt_phase_iff {L t g : ℝ} (m₁ m₂ : ℝ)
  (hL : 0 < L) (hg : g ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S <
      PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S ↔
    ∃ q ∈ S,
      PhyslibColdAtoms.Mixtures.Contact.transferGap (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
          (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L) q ≠
        0
```

Hypotheses:

- `hL : 0 < L`
- `hg : g ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentRemainder_scale`

The phase weights are independent of the coupling, so the state
bound scales quadratically with the real coupling scale ε.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentRemainder_scale (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L (ε * g) t p i S =
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S
```

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError_scaled_le_coherent`

Error of the state at the actual coupling εg in terms of the
estimate at reference coupling g.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairStateError_scaled_le_coherent {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g ε : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentCost_lt_of_covers`

**A strict reduction of the squared error bound.** At every
positive time the first lattice step suffices. Both the scale and
the reference coupling must be nonzero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentCost_lt_of_covers {m₁ m₂ L t g ε Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (hg : g ≠ 0) (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  {S : Finset (Fin 3 → ℤ)} (hQ : 2 * Real.pi / L ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S) <
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hg : g ≠ 0`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hQ : 2 * Real.pi / L ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_coherent_error_le`

**Finite error in the scaled coefficient.** The coherent bound
controls both the squared remainder and its interference with the
leading amplitudes.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_coherent_error_le {m₁ m₂ L t ε : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have F := L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have B :=
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S);
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤
    2 * √(F * B) + B
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentCost_factor`

**Factoring the cost.** For any comparison scale Q, the density
of transfer labels enters linearly and the coherent weight per unit
volume enters quadratically.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentCost_factor {L t Q : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L)
  (ht : 0 < t) (hQ : 0 < Q) (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  have A := insert 0 S;
  have W :=
    PhyslibColdAtoms.Mixtures.Contact.coherentWeight (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L) t A;
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S) =
    ε ^ 2 * t * Q ^ 3 * (g ^ 4 / ↑Constants.ℏ ^ 2 * (↑A.card / (L * Q) ^ 3) * (W / L ^ 3) ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
