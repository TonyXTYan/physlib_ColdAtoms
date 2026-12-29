# The contribution of large transfers to the coherent phase sum

Module `PhyslibColdAtoms.Mixtures.CoherentLower`, source [`PhyslibColdAtoms/Mixtures/CoherentLower.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentLower.lean).

## Overview

The real parts of the integrated return phases all have the same sign
at positive energy gaps. Outside a fixed cube through R the gaps are
positive. After averaging for long enough, the projection of each of
these phases onto the negative real axis is at least half the inverse
gap. The modes inside the cube may have either sign of gap, so their
separate phase weights bound the loss from cancellation.

Coverage through Q forces the inclusion of a cube through Q/4. Within
it the gaps are at most a constant times Q². The number of sites in this
cube per unit volume grows at least as Q³. After removing the fixed cube
the resulting lower bound grows at least linearly in Q.

## Key results

* `coherentWeight_volume_lower` compares the coherent weight and the
  possible loss inside the fixed cube with an explicit lower bound.
* `eventually_coherentWeight_volume_lower` gives a positive multiple of Q
  for growing boxes, times and cut-offs.

## Hypotheses

Assume positive reduced mass, box side L, time t and radii R and Q.
The fixed R is at least four times the incident relative wave number.
Cover all nonzero transfers through Q. For the finite estimate take
Q ≥ R, spacing 2π/L ≤ Q/4 and tħ²R²/(4μ) ≥ 2ħ. These inequalities hold
eventually as L, t and Q grow. The lower bound concerns a phase weight
plus the possible loss, and gives no lower bound on the actual state error.

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight_volume_lower`

**Lower bound after projection.** Every retained mode outside the
cube through R has positive gap. Count only those inside the smaller
cube through Q/4, and allow all sites within the cube through R to
cancel part of their contribution.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentWeight_volume_lower {μ L t Q R : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {S : Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hL : 0 < L)
  (ht : 0 < t) (hQ : 0 < Q) (hR : 0 < R) (hK : 4 * ‖K‖ ≤ R) (hRQ : R ≤ Q)
  (hh : 2 * Real.pi / L ≤ Q / 4)
  (htime : 2 * ↑Constants.ℏ ≤ t * (↑Constants.ℏ ^ 2 * R ^ 2 / (4 * μ)))
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) :
  have A := insert 0 S;
  have h := 2 * Real.pi / L;
  ((1 / (4 * Real.pi)) ^ 3 * Q ^ 3 - (R / Real.pi + 3 / L) ^ 3) /
      (2 * (2 * ↑Constants.ℏ ^ 2 / μ * Q ^ 2)) ≤
    PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ K h t A / L ^ 3 +
      PhyslibColdAtoms.Mixtures.Contact.phaseSum μ K h t
          (A ∩ PhyslibColdAtoms.BoxSum.cutoffCube h R) /
        L ^ 3
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hK : 4 * ‖K‖ ≤ R`
- `hRQ : R ≤ Q`
- `hh : 2 * Real.pi / L ≤ Q / 4`
- `htime : 2 * ↑Constants.ℏ ≤ t * (↑Constants.ℏ ^ 2 * R ^ 2 / (4 * μ))`
- `hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_coherentWeight_volume_lower`

**Linear growth after allowing for the fixed cube.** The coherent
weight and the sum of the separate weights in the cube through R,
divided by volume, together exceed a fixed positive multiple of Q
for all sufficiently large boxes, times and cut-offs.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_coherentWeight_volume_lower {μ R : ℝ} {L t Q : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} {S : ℕ → Finset (Fin 3 → ℤ)} (hμ : 0 < μ)
  (hR : 0 < R) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop) (hK : ∀ᶠ (n : ℕ) in Filter.atTop, 4 * ‖K n‖ ≤ R)
  (hS :
    ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)) :
  ∃ b,
    0 < b ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        have A := insert 0 (S n);
        have h := 2 * Real.pi / L n;
        b * Q n ≤
          PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ (K n) h (t n) A / L n ^ 3 +
            PhyslibColdAtoms.Mixtures.Contact.phaseSum μ (K n) h (t n)
                (A ∩ PhyslibColdAtoms.BoxSum.cutoffCube h R) /
              L n ^ 3
```

Hypotheses:

- `hμ : 0 < μ`
- `hR : 0 < R`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hK : ∀ᶠ (n : ℕ) in Filter.atTop, 4 * ‖K n‖ ≤ R`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
