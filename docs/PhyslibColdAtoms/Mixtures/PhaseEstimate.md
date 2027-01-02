# Bounding the sum of phase weights

Module `PhyslibColdAtoms.Mixtures.PhaseEstimate`, source [`PhyslibColdAtoms/Mixtures/PhaseEstimate.lean`](../../../PhyslibColdAtoms/Mixtures/PhaseEstimate.lean).

## Overview

Separate a fixed neighbourhood of the incident mode from the large
transfers. The inner cube has a bounded number of labels per unit volume
and each weight is at most t/(2ħ). Outside it the kinetic energy gap
grows at least quadratically with the transfer length. The inverse
squares on successive cubical shells cost at most a constant per shell.

After division by volume this gives a term proportional to time and
a term proportional to the cut-off. The estimate also allows transfers
outside the cut-off cube. Each such site contributes at most a constant
times 1/Q².

## Key results

* `phaseBound_tail_le` gives a time-independent bound at large transfer.
* `phaseSum_volume_split_le` keeps the exact sum of weights in the inner cube.
* `phaseSum_volume_le` bounds the sum per unit volume for an arbitrary
  finite set satisfying the count bound.
* `phaseCost_le` controls the cost of the squared remainder without
  summing over the modes.

## Hypotheses

Take positive masses, side length L, time t and comparison scales R and Q.
The radius R is at least four times the incident relative wave number.
D bounds the number of sites divided by (LQ)³, counting zero once in the
cost estimate. No assumption about coverage of the low transfers is
needed for the remainder alone.

### `PhyslibColdAtoms.Mixtures.Contact.phaseBound_tail_le`

**Phase bound outside the low-energy region.** For a nonzero
transfer of length at least 4‖K‖ the gap is positive and the weight
is bounded by 8μ/ħ² times the inverse squared transfer length.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseBound_tail_le {μ : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (h t : ℝ) {q : Fin 3 → ℤ}
  (hK : 4 * ‖K‖ ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖)
  (hq : 0 < ‖PhyslibColdAtoms.BoxSum.point h q‖) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) (t / 2)
      (PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q) ≤
    8 * μ / ↑Constants.ℏ ^ 2 * (1 / ‖PhyslibColdAtoms.BoxSum.point h q‖ ^ 2)
```

Hypotheses:

- `hμ : 0 < μ`
- `hK : 4 * ‖K‖ ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖`
- `hq : 0 < ‖PhyslibColdAtoms.BoxSum.point h q‖`

### `PhyslibColdAtoms.Mixtures.Contact.phaseSum_volume_split_le`

**Separate the near transfers.** Leave the sum in the inner cube
unchanged and estimate only the contribution of the other transfers.
The inner radius R and the comparison scale Q need not agree.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseSum_volume_split_le {μ L Q R D : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {A : Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hL : 0 < L)
  (t : ℝ) (hQ : 0 < Q) (hR : 0 < R) (hK : 4 * ‖K‖ ≤ R) (hD : ↑A.card / (L * Q) ^ 3 ≤ D) :
  have h := 2 * Real.pi / L;
  PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t A / L ^ 3 ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t
          (A ∩ PhyslibColdAtoms.BoxSum.cutoffCube h R) /
        L ^ 3 +
      Q * (8 * μ / ↑Constants.ℏ ^ 2 * (26 * (1 + 2 * Real.pi / (L * Q)) / (2 * Real.pi) ^ 3 + D))
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hK : 4 * ‖K‖ ≤ R`
- `hD : ↑A.card / (L * Q) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.phaseSum_volume_le`

**Bound per unit volume.** Use the time estimate inside a cube
through R, the gap estimate elsewhere and a count bound at scale Q.
The two radii need not agree.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseSum_volume_le {μ L t Q R D : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {A : Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hL : 0 < L)
  (ht : 0 ≤ t) (hQ : 0 < Q) (hR : 0 < R) (hK : 4 * ‖K‖ ≤ R) (hD : ↑A.card / (L * Q) ^ 3 ≤ D) :
  PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K (2 * Real.pi / L) t A / L ^ 3 ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseSumBound μ L t Q R D
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `ht : 0 ≤ t`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hK : 4 * ‖K‖ ≤ R`
- `hD : ↑A.card / (L * Q) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.phaseCost_le`

**Perturbation cost for a finite set of transfers.** The bound uses
only the physical parameters and a bound D on the normalised site count.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseCost_le {L t Q R D m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (hR : 0 < R) (g ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ))
  (hK : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R)
  (hD : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.phaseRemainder m₁ m₂ L g t p i S) ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseCostBound (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      L t Q R D g ε
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hK : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R`
- `hD : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D`
