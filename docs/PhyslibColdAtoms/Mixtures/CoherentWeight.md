# Interference in a sum over momentum transfers

Module `PhyslibColdAtoms.Mixtures.CoherentWeight`, source [`PhyslibColdAtoms/Mixtures/CoherentWeight.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentWeight.lean).

## Overview

In a contact collision every free mode excited by the incoming pair
has the same image under a second application of the interaction.
The complex amplitudes therefore add. Average the norm of this sum
over the observation interval. The free propagation of each mode
reverses the sign of the energy gap in its integrated phase.

The incident label contributes at zero gap. Any mode with nonzero gap
makes the average strictly smaller than the sum of the individual
averages, even at arbitrarily short positive times. A set covering
the first lattice shell always includes such a mode.

## Key results

* `coherentWeight` averages the norm of the complex sum.
* `coherentWeight_le_phaseSum` compares it with the separate phase bounds.
* `coherentWeight_lt_phaseSum_iff` characterises strict improvement
  when the incident label is included.
* `coherentWeight_lt_of_covers` gives strict improvement by coverage alone.

## Hypotheses

The set of labels is finite. The strict comparison requires positive
time. The geometric criterion assumes positive reduced mass and spacing
and includes all nonzero transfers through at least one lattice step.
All comparisons concern error estimates.

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight`

**Mean coherent weight.** Sum the return amplitudes at each time
before taking a norm. At time zero the weight is defined to be zero.

```lean
def PhyslibColdAtoms.Mixtures.Contact.coherentWeight (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3)
  (h t : ℝ) (A : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def coherentWeight (μ : ℝ) (K : Space3) (h t : ℝ) (A : Finset (Fin 3 → ℤ)) : ℝ :=
  (∫ s in (0 : ℝ)..t, ‖∑ q ∈ A, phaseIntegral ℏ s (-transferGap μ K h q)‖) / t
```

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight_nonneg`

The averaged weight is nonnegative.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentWeight_nonneg {t : ℝ} (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (h : ℝ) (ht : 0 ≤ t) (A : Finset (Fin 3 → ℤ)) :
  0 ≤ PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ K h t A
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight_le_phaseSum`

**Comparison at finite time.** The coherent sum never costs more
than the sum of the individual midpoint bounds.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentWeight_le_phaseSum {t : ℝ} (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (h : ℝ) (ht : 0 ≤ t) (A : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ K h t A ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t A
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight_lt_phaseSum_iff`

**Resonance is the only equality case in the presence of the
incident mode.** A nonzero gap forces strict interference even if
the separate midpoint bound still uses t/(2ħ) on every mode.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentWeight_lt_phaseSum_iff {t : ℝ} {A : Finset (Fin 3 → ℤ)}
  (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3) (h : ℝ) (ht : 0 < t) (hz : 0 ∈ A) :
  PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ K h t A <
      PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t A ↔
    ∃ q ∈ A, PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q ≠ 0
```

Hypotheses:

- `ht : 0 < t`
- `hz : 0 ∈ A`

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight_lt_of_covers`

Covering all transfers through the first lattice step guarantees
strict improvement at every positive time and every incident momentum.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentWeight_lt_of_covers {μ h t Q : ℝ} {S : Finset (Fin 3 → ℤ)}
  (hμ : 0 < μ) (K : PhyslibColdAtoms.Scattering.Space3) (hh : 0 < h) (ht : 0 < t) (hQ : h ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers h Q S) :
  PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ K h t (insert 0 S) <
    PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t (insert 0 S)
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`
- `ht : 0 < t`
- `hQ : h ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers h Q S`
