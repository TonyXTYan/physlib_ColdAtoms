# Energy gaps in the contact remainder

Module `PhyslibColdAtoms.Mixtures.PhaseRemainder`, source [`PhyslibColdAtoms/Mixtures/PhaseRemainder.lean`](../../../PhyslibColdAtoms/Mixtures/PhaseRemainder.lean).

## Overview

Each component of the contact interaction applied to the incident ket
picks up a phase under free evolution. Integrating that phase first
limits the weight of a transfer with energy gap Δ to the smaller of
t/(2ħ) and 2/|Δ|. At zero gap we keep the resonant weight t/(2ħ).

There are d terms, counting the incident label once. A second application
of the interaction to any one of these components gives the same norm
√d (g/L³)². This leaves a sum of scalar weights. Using the time bound
on every weight recovers the estimate for the incoming plane wave.

## Key results

* `pairStateError_le_phase` bounds the state error by the weighted sum.
* `phaseRemainder_le_incoming` compares it with the bound ignoring the gaps.
* `phaseRemainder_lt_incoming_iff` characterises strict improvement.
* `coefficient_phase_error_le` bounds the error in the scaled collision rate.
* `phaseCost_factor` separates the number of sites and the sum of weights.

## Hypotheses

The two masses and the side of the periodic box are positive. Use one
plane wave of each species, diagonal kinetic energies and real mixed
contact coupling. The transfer set is finite and may omit zero. The
state estimate includes t = 0. The scaled rate takes t positive and
coupling εg with ε nonzero.

### `PhyslibColdAtoms.Mixtures.Contact.phaseSum`

Sum of the bounds on the time-averaged integrated phases, with the
factor 1/ħ included. The set A specifies precisely which sites to count.

```lean
def PhyslibColdAtoms.Mixtures.Contact.phaseSum (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3)
  (h t : ℝ) (A : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def phaseSum (μ : ℝ) (K : Space3) (h t : ℝ) (A : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑ q ∈ A, phaseBound ℏ (t / 2) (transferGap μ K h q)
```

### `PhyslibColdAtoms.Mixtures.Contact.phaseSum_nonneg`

The phase weights are nonnegative at nonnegative observation time.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseSum_nonneg {t : ℝ} (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (h : ℝ) (ht : 0 ≤ t) (A : Finset (Fin 3 → ℤ)) :
  0 ≤ PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t A
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.phaseSum_le_time`

Treating all transfers as resonant gives a bound proportional
to the number of modes.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseSum_le_time (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3)
  (h t : ℝ) (A : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t A ≤ ↑A.card * (t / 2 / ↑Constants.ℏ)
```

### `PhyslibColdAtoms.Mixtures.Contact.phaseRemainder`

Remainder bound retaining the oscillation of each mode. The
incident mode contributes its zero-gap term even if S omits zero.

```lean
def PhyslibColdAtoms.Mixtures.Contact.phaseRemainder (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def phaseRemainder (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let A := insert (0 : Fin 3 → ℤ) S
  t / ℏ * (phaseSum (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
    (2 * π / L) t A * (√(A.card : ℝ) * (g / L ^ 3) ^ 2))
```

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError_le_phase`

**Remainder in the one-pair state.** Free evolution resolves the
individual transfers before the second application of the interaction.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairStateError_le_phase {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L g t p i S ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.phaseRemainder_le_incoming`

**Comparison for every finite transfer set.** Keeping the energy gaps
never increases the incoming-state remainder estimate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseRemainder_le_incoming {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L)
  (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S ≤
    PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.phaseRemainder_lt_incoming_iff`

**When the estimate improves strictly.** For nonzero coupling and
positive time, one transfer satisfying |Δ|t > 4ħ is necessary and sufficient
for a strictly smaller remainder bound. This compares bounds only.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseRemainder_lt_incoming_iff {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L)
  {g : ℝ} (hg : g ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S <
      PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S ↔
    ∃ q ∈ S,
      4 * ↑Constants.ℏ <
        |PhyslibColdAtoms.Mixtures.Contact.transferGap
              (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
              (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L) q| *
          t
```

Hypotheses:

- `hL : 0 < L`
- `hg : g ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.phaseRemainder_scale`

The energy gaps are independent of the interaction strength.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseRemainder_scale (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L (ε * g) t p i S =
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S
```

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError_scaled_le_phase`

A change in the sign of the scale leaves the state bound unchanged.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairStateError_scaled_le_phase {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g ε : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_phase_error_le`

**Error in the scaled collision coefficient.** At reference coupling
g the weighted sum determines the cost B of the squared state error.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_phase_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have F := L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have B :=
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S);
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤
    2 * √(F * B) + B
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.phaseCost_factor`

**Dependence on the mode count and integrated phases.** The cost
uses the first power of the number of sites per (LQ)³ and the square
of the phase sum per unit volume, for any positive comparison scale Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseCost_factor {L t : ℝ} (m₁ m₂ : ℝ) {Q : ℝ} (hL : 0 < L)
  (ht : 0 < t) (hQ : 0 < Q) (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  have A := insert 0 S;
  have W :=
    PhyslibColdAtoms.Mixtures.Contact.phaseSum (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L) t A;
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S) =
    ε ^ 2 * t * Q ^ 3 * (g ^ 4 / ↑Constants.ℏ ^ 2 * (↑A.card / (L * Q) ^ 3) * (W / L ^ 3) ^ 2)
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
