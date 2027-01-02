# A uniform error bound for the exact collision coefficient

Module `PhyslibColdAtoms.Mixtures.SpectralRate`, source [`PhyslibColdAtoms/Mixtures/SpectralRate.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralRate.lean).

## Overview

For an incident pair of relative speed v, compare the scaled rate
from the exact evolution with 4πa²v. The difference is bounded by
a constant times

  t²/L + 1/√t + |ε|(Q + log t).

The constant is independent of the observation time, the size of the
box, the incoming labels and the set of transfers. This estimate
allows the incident speed to vary without converging. It compares
the rate to the coefficient at the speed in the same box.

## Key results

* `exists_leadingErrors_le` bounds the spatial and time terms.
* `exists_pairErrorCost_le` bounds the squared error in units of the rate.
* `exists_spectralRate_error_le` includes the state error and its
  interference with the first correction.

## Hypotheses

Fix positive masses, a real scattering length, an upper bound on
relative speed and a bound on the site count per (LQ)³. Cover all
nonzero transfers through Q. The cut-off is sufficiently large,
2π/L ≤ 1, t ≥ 1, t ≥ ℏ and t²/L ≤ 1. The scale ε is nonzero with
|ε|(Q + log t) sufficiently small. The constants in the estimate
are existential and need not be optimal.

### `PhyslibColdAtoms.Mixtures.Contact.exists_leadingErrors_le`

**Spatial and time errors.** For a fixed integration radius R,
the three terms of the leading estimate are controlled by t²/L and
1/√t. Application to a rate requires the geometric conditions of
`leadingRate_error_le`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_leadingErrors_le {μ R : ℝ} (hμ : 0 < μ) (g : ℝ)
  (hR : 0 < R) :
  ∃ C,
    0 < C ∧
      ∀ {L t Q : ℝ} {K : PhyslibColdAtoms.Scattering.Space3},
        0 < L →
          2 * Real.pi / L ≤ 1 →
            1 ≤ t →
              1 ≤ Q →
                ‖K‖ ≤ R →
                  PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
                        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t
                          (2 * Real.pi / L) R +
                      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t ≤
                    C * (t ^ 2 / L + 1 / √t)
```

Hypotheses:

- `hμ : 0 < μ`
- `hR : 0 < R`

### `PhyslibColdAtoms.Mixtures.Contact.exists_pairErrorCost_le`

**A uniform estimate before adding the leading term.** The time
need only be bounded by the side, and coverage of a ball is unnecessary.
The constants are uniform over incident wave numbers bounded by R.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_pairErrorCost_le {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (g R D : ℝ) :
  ∃ b B,
    0 < b ∧
      b ≤ 1 ∧
        0 < B ∧
          ∀ {L t Q ε : ℝ} {p i : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)},
            0 < L →
              2 * Real.pi / L ≤ 1 →
                1 ≤ t →
                  ↑Constants.ℏ ≤ t →
                    t ≤ L →
                      1 ≤ Q →
                        ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R →
                          ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D →
                            ε ≠ 0 →
                              |ε| * (Q + Real.log t) ≤ b →
                                PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ L g t ε p i
                                    S ≤
                                  B * (|ε| * (Q + Real.log t) + 1 / √t) ^ 2
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`

### `PhyslibColdAtoms.Mixtures.Contact.exists_spectralRate_error_le`

**Uniform error against the coefficient at the actual speed.**
The minimum cut-off R, smallness threshold b and constant C depend
only on the two masses, the scattering length, the speed bound V and
the count bound D. There is no lower bound on the relative speed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_spectralRate_error_le {m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) {V : ℝ} (hV : 0 ≤ V) (D : ℝ) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  ∃ R b C,
    0 < R ∧
      0 < b ∧
        0 < C ∧
          ∀ {L t Q ε : ℝ} {p i : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)},
            0 < L →
              2 * Real.pi / L ≤ 1 →
                1 ≤ t →
                  ↑Constants.ℏ ≤ t →
                    t ^ 2 / L ≤ 1 →
                      R ≤ Q →
                        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
                                PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖ ≤
                            V →
                          PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S →
                            ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D →
                              ε ≠ 0 →
                                |ε| * (Q + Real.log t) ≤ b →
                                  |L ^ 3 *
                                          (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L
                                              (ε * g) t p i S /
                                            ε ^ 2) -
                                        4 * Real.pi * a ^ 2 *
                                          ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
                                              PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖| ≤
                                    C * (t ^ 2 / L + 1 / √t + |ε| * (Q + Real.log t))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hV : 0 ≤ V`
