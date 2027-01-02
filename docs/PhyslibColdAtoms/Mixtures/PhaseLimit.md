# Joint collision limit with the free phases retained

Module `PhyslibColdAtoms.Mixtures.PhaseLimit`, source [`PhyslibColdAtoms/Mixtures/PhaseLimit.lean`](../../../PhyslibColdAtoms/Mixtures/PhaseLimit.lean).

## Overview

In each finite periodic box start with two incident plane waves and
evolve them with the full contact Hamiltonian. Sum the probabilities
of all nonzero transfers and divide by the observation time. Scale this
rate at coupling εg by L³/ε².

The incoming relative speed may approach any finite value v. This keeps
the incident wave number bounded. Split off a fixed cube large enough
to contain the possible resonant transfers. The sum of phase weights
per unit volume is bounded by a term proportional to t in this cube
and a term proportional to Q outside. The squared state error therefore
costs a vanishing amount when ε²t³Q³ and ε²tQ⁵ both tend to zero.

## Key results

* `phase_totalRate_le` bounds the error at finite parameters without a mode sum.
* `tendsto_exactRate_phase_of_count` gives the exact limit for general transfer sets.
* `tendsto_exactRate_phase` specialises the result to the rounded cube.

## Hypotheses

Use one atom of each species, positive masses, diagonal free kinetic
energies and a real mixed contact coupling with reference value g = 2πħ²a/μ
for reduced mass μ. The side L, time t and cut-off Q tend to infinity,
t²/L tends to zero and ε is eventually nonzero. Both perturbation scales
above must vanish. Include all nonzero transfers through Q and keep the
number of sites per (LQ)³ bounded. These conditions suffice for the limit.
No necessity for the dynamics or fixed-coupling limit is asserted.

### `PhyslibColdAtoms.Mixtures.Contact.phase_totalRate_le`

**Finite error with cancellation.** The leading discrepancy E
accounts for truncation, the lattice and finite time. B bounds the
squared remainder cost and the square root bounds the interference.
The same radius R controls the lattice estimate and the phase estimate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phase_totalRate_le {m₁ m₂ L t Q R D ε : ℝ}
  {S : Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0)
  (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S)
  (hD : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D) (hR : 2 * (2 * Real.pi / L) ≤ R)
  (hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L) :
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
  have B := PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ L t Q R D g ε;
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
- `hD : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D`
- `hR : 2 * (2 * Real.pi / L) ≤ R`
- `hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_phase_of_count`

**Golden rule with a bounded number of sites per (LQ)³.** All
nonzero transfers through Q are retained. Additional sites may have
arbitrary momenta. The conditions ε²t³Q³ → 0 and ε²tQ⁵ → 0 allow
independent growth of observation time and cut-off.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_phase_of_count {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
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
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0))
  {S : ℕ → Finset (Fin 3 → ℤ)}
  (hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n))
  {D : ℝ} (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * v))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_phase`

**Exact collision limit in the rounded cube.** The coverage and
count hypotheses follow from the cube geometry. The limiting speed
may vanish and the coupling scale can have either sign.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_phase {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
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
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n);
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * v))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`
