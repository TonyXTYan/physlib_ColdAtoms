# Squared state error in the scaled collision rate

Module `PhyslibColdAtoms.Mixtures.SpectralCost`, source [`PhyslibColdAtoms/Mixtures/SpectralCost.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralCost.lean).

## Overview

For a pair of particles in a periodic box let E be the norm of the
error after the first Dyson correction at coupling εg. The quantity
L³E²/(tε²) measures its contribution to the scaled rate before adding
the interference with the first correction.

The estimate using all shifts gives a bound quadratic in ε for this
cost at fixed time. With a fixed energy interval it suffices to control
the phase sum per unit volume on that interval. The additional term
then decays like 1/t when the squared phase sum at the shorter time is
bounded per unit volume.

## Key results

* `pairErrorCost_le_spectral` applies the estimate for all shifts.
* `pairErrorCost_le_window` uses a bounded interval of shifts.
* `spectral_totalRate_le` includes interference and the errors due to
  truncation, lattice spacing and finite time.

## Hypotheses

The masses, side L and time t are positive. The scale ε is nonzero.
Both bounds use the indicated phase sums for the finite set including
zero and a smallness condition on the intercept times |εg|. Only the
first requires a separate site count. For the comparison with 4πa²v,
use g = 2πℏ²a/μ and cover all nonzero transfers through Q.

### `PhyslibColdAtoms.Mixtures.Contact.pairErrorCost`

The actual squared state error in units of the scaled rate.
Its relation to the rate discrepancy includes an interference term.

```lean
def PhyslibColdAtoms.Mixtures.Contact.pairErrorCost (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
noncomputable def pairErrorCost (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) : ℝ :=
  L ^ 3 / (t * ε ^ 2) * pairStateError m₁ m₂ L (ε * g) t p i S ^ 2
```

### `PhyslibColdAtoms.Mixtures.Contact.pairErrorCost_eq`

Scale the state error by ε² to use the general remainder estimate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairErrorCost_eq {ε : ℝ} (m₁ m₂ L g t : ℝ) (hε : ε ≠ 0)
  (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ L g t ε p i S =
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S / ε ^ 2)
```

Hypotheses:

- `hε : ε ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.pairErrorCost_le_spectral`

**All shifts.** A bound affine in the absolute energy shift gives
a cost proportional to ε² at fixed L, t and Q. The constants M and D
bound the normalised squared phase sum and site count respectively.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairErrorCost_le_spectral {m₁ m₂ L t Q g ε C M D : ℝ}
  {S : Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (hε : ε ≠ 0) (ht : 0 < t)
  (hQ : 0 < Q) (p i : Fin 3 → ℤ) (hC : 0 ≤ C) (hs : |ε * g| * (C * (Q + Real.log t)) ≤ 1 / 2)
  (hd : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D) :
  have A := insert 0 S;
  have Δ :=
    PhyslibColdAtoms.Mixtures.Contact.transferGap (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L);
  (∑ q ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t (Δ q) ^ 2) /
        (L ^ 3 * t) ≤
      M →
    (∀ (y : ℝ),
        (∑ q ∈ A,
              PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t (y - Δ q)) /
            L ^ 3 ≤
          C * (Q + Real.log t) + C * (√(t / Q) + t / L) * |y|) →
      PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ L g t ε p i S ≤
        PhyslibColdAtoms.Mixtures.Contact.spectralCostBound L t Q ε g M C D
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hC : 0 ≤ C`
- `hs : |ε * g| * (C * (Q + Real.log t)) ≤ 1 / 2`
- `hd : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.pairErrorCost_le_window`

**Bounded interval of shifts.** The squared sum at τ controls the
part of the error outside the interval. Its coefficient is independent
of the number of sites and of the coupling scale.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairErrorCost_le_window {m₁ m₂ L t g ε C M N τ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (hε : ε ≠ 0) (hτ : 0 < τ) (ht : τ ≤ t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) (hs : |ε * g| * C ≤ 1 / 2) :
  have A := insert 0 S;
  have Δ :=
    PhyslibColdAtoms.Mixtures.Contact.transferGap (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L);
  (∑ q ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t (Δ q) ^ 2) /
        (L ^ 3 * t) ≤
      M →
    (∑ q ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) τ (Δ q) ^ 2) /
          L ^ 3 ≤
        N →
      (∀ (y : ℝ),
          |y| ≤ 2 * ↑Constants.ℏ / τ →
            (∑ q ∈ A,
                  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t
                    (y - Δ q)) /
                L ^ 3 ≤
              C) →
        PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ L g t ε p i S ≤
          36 * (ε * C) ^ 2 * g ^ 4 * M + 121 * g ^ 2 * N / t
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `hτ : 0 < τ`
- `ht : τ ≤ t`
- `hs : |ε * g| * C ≤ 1 / 2`

### `PhyslibColdAtoms.Mixtures.Contact.spectral_totalRate_le`

**Total error at finite volume and time.** Either estimate on the
squared state error can be used for B. The term with the square root
accounts for interference with the leading amplitude.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectral_totalRate_le {m₁ m₂ L t Q ε : ℝ} {S : Finset (Fin 3 → ℤ)}
  {R B : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0) (ht : 0 < t)
  (p i : Fin 3 → ℤ) (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) (hR : 2 * (2 * Real.pi / L) ≤ R)
  (hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L)
  (hb :
    PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ L
        (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a) t ε p i S ≤
      B) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have A :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  have E :=
    PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t (2 * Real.pi / L) R +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t;
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
    2 * √((A + E) * B) + B + E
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
- `hb : PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ L (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a) t ε p i S ≤ B`
