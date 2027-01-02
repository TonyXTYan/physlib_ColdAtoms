# Spectral error estimates for a contact pair

Module `PhyslibColdAtoms.Mixtures.SpectralPair`, source [`PhyslibColdAtoms/Mixtures/SpectralPair.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralPair.lean).

## Overview

An incoming pair couples equally to every retained transfer. Each of
the resulting orthonormal free modes returns to the same vector on
applying the interaction. The incident transfer occurs exactly once.

Projecting the first Dyson error onto eigenvectors of the interacting
Hamiltonian gives two estimates. Both use sums of free phase bounds.
The estimate using all energy shifts is fourth order in the coupling
for the squared error. The second needs only a bounded interval of
shifts. Its extra term depends on the squared phase bounds at a fixed
shorter time and is useful at long observation times.

## Key results

* `pairStateError_spectral_sq_le` gives both estimates for a finite box.

## Hypotheses

Take positive masses, box side L and observation time t. The coupling
g is real. The sum of the phase bounds per unit volume has intercept
C with |g| C ≤ 1/2. Use either an affine bound in the absolute shift
with nonnegative slope B or a constant bound for shifts of magnitude
at most 2ℏ/τ, with 0 < τ ≤ t. No condition on the spacing of the exact
energy levels is required.

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError_spectral_sq_le`

**Two bounds on the squared state error.** The sum W uses
shifted gaps, while the squared sum U uses only the free gaps
relative to the incident energy. Both estimates include zero gaps.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairStateError_spectral_sq_le {m₁ m₂ L t g C : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
  (hs : |g| * C ≤ 1 / 2) :
  have A := insert 0 S;
  have Δ :=
    PhyslibColdAtoms.Mixtures.Contact.transferGap (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L);
  have W := fun y =>
    (∑ q ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t (y - Δ q)) /
      L ^ 3;
  have U := fun s =>
    ∑ q ∈ A, PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) s (Δ q) ^ 2;
  have E := PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L g t p i S ^ 2;
  (∀ (B : ℝ),
      0 ≤ B →
        (∀ (y : ℝ), W y ≤ C + B * |y|) →
          E ≤ (g / L ^ 3) ^ 4 * (72 * (L ^ 3 * C) ^ 2 * U t + 2 * (L ^ 3 * B) ^ 2 * ↑A.card)) ∧
    ∀ (τ : ℝ),
      0 < τ →
        τ ≤ t →
          (∀ (y : ℝ), |y| ≤ 2 * ↑Constants.ℏ / τ → W y ≤ C) →
            E ≤ (g / L ^ 3) ^ 2 * (36 * (|g| * C) ^ 2 * U t + 121 * U τ)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hs : |g| * C ≤ 1 / 2`
