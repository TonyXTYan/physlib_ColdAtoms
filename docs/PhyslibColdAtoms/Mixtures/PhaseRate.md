# The phase sum for bounded momentum transfers

Module `PhyslibColdAtoms.Mixtures.PhaseRate`, source [`PhyslibColdAtoms/Mixtures/PhaseRate.lean`](../../../PhyslibColdAtoms/Mixtures/PhaseRate.lean).

## Overview

A transfer with energy gap close to zero may carry a phase weight
proportional to the observation time t. The leading rate limits the
number of transfers that can remain close to resonance. To see this,
use reference coupling one and add the incident mode back to the
probability sum. Its contribution is exactly (t/ħ)² for a unit matrix
element.

A uniform bound on the leading coefficient from time r to t now
controls the sum of phase weights. In any fixed cube of transfers,
the number of modes per unit volume is bounded. Taking r = log t
shows that the sum of their weights per unit volume grows at most
logarithmically, including when the limiting relative speed is zero.

## Key results

* `sum_firstProbability_eq` restores the incident mode to the leading sum.
* `phaseSum_le_of_finiteRate` turns a bound on the leading coefficient
  throughout an interval into a phase sum estimate.
* `eventually_phaseSum_near_le` gives logarithmic growth for a fixed cube.

## Hypotheses

Use one incident pair with positive masses and free kinetic energies
in a periodic box. The limit takes the box side L, time t and cut-off
Q to infinity with t²/L tending to zero and relative speed converging.
Eventually the transfer set covers all nonzero transfers through Q.
The smaller cube has any fixed positive radius R. No spacing between
energy levels is assumed.

### `PhyslibColdAtoms.Mixtures.Contact.sum_firstProbability_eq`

**Probability sum including the incident mode.** For reference
coupling one the contact matrix element is 1/L³. Multiplying by L⁶
restores the unit matrix element. The zero transfer adds (t/ħ)²
whether or not it was listed in S.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.sum_firstProbability_eq {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  ∑ q ∈ insert 0 S,
      PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability (↑Constants.ℏ) t
        (PhyslibColdAtoms.Mixtures.Contact.transferGap μ K (2 * Real.pi / L) q) 1 =
    (t / ↑Constants.ℏ) ^ 2 +
      L ^ 3 * t * (L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L 1 t p i S)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.phaseSum_le_of_finiteRate`

**Finite bound from a time interval.** Suppose the leading rate
at reference coupling one, multiplied by the volume, is bounded by B
from r to t. The estimate holds for any subset of the retained modes
including or excluding the incident mode.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseSum_le_of_finiteRate {m₁ m₂ L t r B : ℝ}
  {A S : Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (hr : 0 < r) (hrt : r ≤ t)
  (p i : Fin 3 → ℤ) (hA : A ⊆ insert 0 S)
  (hF :
    ∀ s ∈ Set.Icc r t, L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L 1 s p i S ≤ B) :
  PhyslibColdAtoms.Mixtures.Contact.phaseSum (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
        (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i) (2 * Real.pi / L) t A /
      L ^ 3 ≤
    ↑A.card / L ^ 3 * (2 * r / ↑Constants.ℏ) +
      8 * ↑Constants.ℏ * ((B + t / (L ^ 3 * ↑Constants.ℏ ^ 2)) * Real.log (t / r))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hr : 0 < r`
- `hrt : r ≤ t`
- `hA : A ⊆ insert 0 S`
- `hF : ∀ s ∈ Set.Icc r t, L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L 1 s p i S ≤ B`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSum_near_le`

**Logarithmic phase sum per unit volume.** Retain the sites of
any fixed rounded cube that belong to the transfer set, with the
incident site included once. The estimate allows additional sites
at arbitrary distance and puts no restriction on their number.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSum_near_le {m₁ m₂ v R : ℝ} {L t Q : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖)
      Filter.atTop (nhds v))
  {S : ℕ → Finset (Fin 3 → ℤ)}
  (hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n))
  (hR : 0 < R) :
  ∃ C,
    ∀ᶠ (n : ℕ) in Filter.atTop,
      PhyslibColdAtoms.Mixtures.Contact.phaseSum (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
            (PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ (L n) (p n) (i n))
            (2 * Real.pi / L n) (t n)
            (insert 0 (S n) ∩ PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) R) /
          L n ^ 3 ≤
        C * Real.log (t n)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hR : 0 < R`
