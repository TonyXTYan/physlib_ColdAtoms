# Four sources of error in the collision coefficient

Module `PhyslibColdAtoms.Mixtures.RateBudget`, source [`PhyslibColdAtoms/Mixtures/RateBudget.lean`](../../../PhyslibColdAtoms/Mixtures/RateBudget.lean).

## Overview

For a single distinguishable pair, the golden rule gives the coefficient
4πa² times the relative speed. To compare it with exact evolution at coupling
εg, sum the exact transition rates into the retained nonzero transfers,
divide by ε² and multiply by the volume L³.

The comparison proceeds in four steps. Replace the exact rate by the leading
sum, include all nonzero transfers, replace the lattice by an integral, then
compare the finite-time integral with the golden rule. Each step contributes
a separate upper bound. The first uses the norm of the interaction on the
finite sector. The other three are explicit functions of the physical
parameters, the cut-off Q and a free radius R for the integration estimate.

## Key results

* `finiteRate_cutoff_le` estimates the effect of the finite set of modes.
* `finiteRate_spatial_le` compares the leading sum with the continuum at time t.
* `totalRate_error_le` adds the errors from finite coupling and observation time.
* `finiteRate_refine_le` gives a sequence of finite cubes at fixed incoming
  velocities whose spatial error bound decreases at least as fast as 1/n.
* `tendsto_finiteRate_refine` takes the cut-off and box limits together at fixed time.

## Hypotheses

The two masses, box side and time are positive. The atoms have free kinetic
energies and a real contact interaction. All nonzero transfers through Q
must be available. At spacing h = 2π/L, both Q and R are at least 2h and
both Q and R − h are at least four times the incident relative wave number.
The scaled exact rate requires ε ≠ 0 and g = 2πℏ²a/μ. The norm in the first
error can grow with the number of modes. The refinement result concerns the
leading sum at fixed time and makes no uniform claim about the exact dynamics.

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_cutoff_le`

**Finite transfer cut-off.** After multiplying by volume, the leading
finite rate differs from the sum over all transfers by at most a constant
divided by Qt. The retained set may have any shape outside the required ball.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_cutoff_le {m₁ m₂ L t Q : ℝ} {S : Finset (Fin 3 → ℤ)}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hK : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S -
        L ^ 3 * PhyslibColdAtoms.Scattering.RelativeStates.boxRate μ K g L t| ≤
    PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 2 * (2 * Real.pi / L) ≤ Q`
- `hK : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_spatial_le`

**From a finite Hamiltonian to the finite-time integral.** The cost of
omitting high transfers is separate from the cost of the reciprocal spacing.
The integration radius R can be varied without changing the mode set.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_spatial_le {m₁ m₂ L t Q R : ℝ} {S : Finset (Fin 3 → ℤ)}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) (hR : 2 * (2 * Real.pi / L) ≤ R)
  (hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S -
        PhyslibColdAtoms.Scattering.RelativeStates.rate μ 1
          (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) (fun x => ↑g) t| ≤
    PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
      PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t (2 * Real.pi / L) R
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 2 * (2 * Real.pi / L) ≤ Q`
- `hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`
- `hR : 2 * (2 * Real.pi / L) ≤ R`
- `hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L`

### `PhyslibColdAtoms.Mixtures.Contact.timeError`

The finite-time error for the continuum contact rate at unit volume.
It is uniform in the incident wave number, including at zero.

```lean
def PhyslibColdAtoms.Mixtures.Contact.timeError (μ g t : ℝ) : ℝ
```

Definition:

```lean
def timeError (μ g t : ℝ) : ℝ :=
  12 * (density μ 1 1 * g ^ 2) / ℏ * √(2 * ℏ / t)
```

### `PhyslibColdAtoms.Mixtures.Contact.leadingRate_error_le`

**Leading coefficient against the golden rule.** At positive time the
error of the finite sum is bounded by the transfer cut-off, lattice and
continuum time errors, with no perturbation term.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.leadingRate_error_le {m₁ m₂ L t Q R : ℝ} {S : Finset (Fin 3 → ℤ)}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) (hR : 2 * (2 * Real.pi / L) ≤ R)
  (hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S -
        4 * Real.pi * a ^ 2 *
          ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
              PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖| ≤
    PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t (2 * Real.pi / L) R +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 2 * (2 * Real.pi / L) ≤ Q`
- `hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`
- `hR : 2 * (2 * Real.pi / L) ≤ R`
- `hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L`

### `PhyslibColdAtoms.Mixtures.Contact.totalRate_error_le`

**Four-term bound against the golden rule.** For nonzero ε and coupling
εg the scaled exact coefficient differs from 4πa² times the relative speed
by at most the sum of the perturbation, cut-off, lattice and time errors.
F and the interaction norm in the perturbation term are evaluated at g.
No unknown discrepancy between a sum and an integral remains.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.totalRate_error_le {m₁ m₂ L t Q R : ℝ} {S : Finset (Fin 3 → ℤ)}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t)
  (p i : Fin 3 → ℤ) (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) (hR : 2 * (2 * Real.pi / L) ≤ R)
  (hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) -
        4 * Real.pi * a ^ 2 *
          ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
              PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖| ≤
    L ^ 3 *
        PhyslibColdAtoms.Mixtures.Contact.scaledRateError ε t F
          (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S) +
      (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
          PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t (2 * Real.pi / L) R +
        PhyslibColdAtoms.Mixtures.Contact.timeError μ g t)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hQ : 2 * (2 * Real.pi / L) ≤ Q`
- `hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`
- `hR : 2 * (2 * Real.pi / L) ≤ R`
- `hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L`

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_refine_le`

**A family of finite boxes with a certified spatial error.** Fix a pair of
incoming modes. Scale both labels and the side length by n⁵ so that the
velocities stay fixed. Take the transfer cut-off and the integration radius
both equal to nQ, where Q = 2h + 4‖K‖ in the original box. The rate coefficient
of this finite sum is within a fixed constant divided by n of the continuum
integral at the same time.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_refine_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) {n : ℕ} (hn : 0 < n) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have N := n ^ 5;
  have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
  |(↑N * L) ^ 3 *
          PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (↑N * L) g t (N • p) (N • i) S -
        PhyslibColdAtoms.Scattering.RelativeStates.rate μ 1
          (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) (fun x => ↑g) t| ≤
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q) /
      ↑n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate_refine`

The leading coefficient tends to the finite-time continuum integral
along this sequence of finite mode sets. Both the transfer cut-off and
the box side grow, with the incoming velocities held fixed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate_refine {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  Filter.Tendsto
    (fun n =>
      have N := n ^ 5;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
      (↑N * L) ^ 3 *
        PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (↑N * L) g t (N • p) (N • i) S)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Scattering.RelativeStates.rate μ 1
        (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) (fun x => ↑g) t))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
