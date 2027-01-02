# The golden rule for a single incoming plane wave

Module `PhyslibColdAtoms.Mixtures.IncomingLimit`, source [`PhyslibColdAtoms/Mixtures/IncomingLimit.lean`](../../../PhyslibColdAtoms/Mixtures/IncomingLimit.lean).

## Overview

For a distinguishable pair in a periodic cube, the interaction sends the
incident ket into d orthogonal modes of equal amplitude. The first factor
in the Dyson bound is therefore smaller by √d than the operator norm.
After multiplication of the rate by L³/ε² the squared remainder costs
at most a constant times ε²t³Q⁹ when d/(LQ)³ is bounded.

The leading sum already converges if the reciprocal lattice resolves
the line shape and the cut-off includes the relevant transfers. Applying
the new remainder estimate gives the same limit for the exact evolution
without an explicit volume factor in the condition on the coupling.

## Key results

* `incoming_totalRate_le` gives a finite error bound without a mode sum.
* `tendsto_exactRate_incoming_of_count` allows any transfer sets with
  the required coverage and a bounded number of sites per (LQ)³.
* `tendsto_exactRate_incoming` gives the result for the rounded cube.

## Hypotheses

There is one atom of each species with positive masses, diagonal kinetic
energies and mixed contact coupling εg, where g = 2πħ²a/μ and μ is the
reduced mass. In the limit the relative speed tends to v, the side L,
time t and cut-off Q grow to infinity, t²/L and ε²t³Q⁹ tend to zero,
and ε is eventually nonzero. These are sufficient conditions. The
argument gives no fixed nonzero coupling limit.

### `PhyslibColdAtoms.Mixtures.Contact.incoming_totalRate_le`

**Finite error for an incident plane wave.** Take transfers inside
the rounded cube that include every nonzero site of length at most Q.
E accounts for truncation, mesh and time. B bounds the contribution from
the squared state error. The cross term accounts for interference.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incoming_totalRate_le {m₁ m₂ L t Q R ε : ℝ}
  {S : Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0)
  (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S)
  (hsub : S ⊆ PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q)
  (hR : 2 * (2 * Real.pi / L) ≤ R)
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
  have B := PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound L t Q g ε;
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
- `hsub : S ⊆ PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q`
- `hR : 2 * (2 * Real.pi / L) ≤ R`
- `hKR : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R - 2 * Real.pi / L`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_incoming_of_count`

**Exact joint limit with a bound on the number of modes.** Include all
nonzero transfers through Q. Additional sites may be at arbitrary momenta
if the total count, including the origin, divided by (LQ)³ stays bounded.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_incoming_of_count {m₁ m₂ v : ℝ}
  {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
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
  (hweak : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds 0))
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
- `hweak : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds 0)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_incoming`

**Golden rule with the incoming-state bound.** The rounded cube of
transfer labels needs only t²/L → 0 and ε²t³Q⁹ → 0 in addition to the
three diverging scales, convergence of the relative speed and eventual
nonvanishing of ε. The limiting speed may be zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_incoming {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ}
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
  (hweak : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds 0)) :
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
- `hweak : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds 0)`
