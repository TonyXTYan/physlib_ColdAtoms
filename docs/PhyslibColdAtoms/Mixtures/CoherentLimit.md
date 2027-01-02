# The joint collision limit with interference

Module `PhyslibColdAtoms.Mixtures.CoherentLimit`, source [`PhyslibColdAtoms/Mixtures/CoherentLimit.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentLimit.lean).

## Overview

Start in one plane wave of each species and evolve the pair with the
full contact Hamiltonian at coupling εg. The observable is the rate
of transfer out of the incident pair, multiplied by L³/ε². Its limit
is the distinguishable cross section times the limiting relative speed.

The sum of phase weights inside a fixed cube costs at most a constant
times log t per unit volume. The rest contributes at most a constant
times the cut-off Q. The resulting sufficient conditions on the coupling
are ε²tQ³(log t)² → 0 and ε²tQ⁵ → 0. Time and cut-off may grow at
different rates.

When log t / Q tends to zero, the coherent weight per unit volume is
also bounded below by a positive constant times Q. In that case the
second condition alone characterises decay of the coherent cost at
nonzero reference coupling.

## Key results

* `coherent_totalRate_le` bounds the finite error against the collision coefficient.
* `tendsto_coherentCost` gives two sufficient conditions.
* `tendsto_coherentCost_zero_iff` identifies the threshold when log t / Q → 0.
* `tendsto_exactRate_coherent_of_count` gives the exact coefficient for
  general sets of transfers with a bound on the count.
* `tendsto_exactRate_coherent` specialises to the rounded cube.

## Hypotheses

Use positive masses, free kinetic energies and real contact coupling.
The side L, time t and cut-off Q grow with t²/L → 0 and the relative
speed converges, possibly to zero. Include all nonzero transfers through
Q and bound the number of sites including zero per (LQ)³. For the exact
rate take g = 2πħ²a/μ with scattering length a and reduced mass μ and
assume ε eventually nonzero. The criterion for the cost gives no lower
bound on the true error. The result does not address a fixed coupling.

### `PhyslibColdAtoms.Mixtures.Contact.coherent_totalRate_le`

**Finite error against the cross section times speed.** Evaluate
the coherent sum on the actual set of modes. This avoids a separate
upper bound on the site count in the finite estimate. The leading
error E accounts for truncation, the lattice and finite time.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherent_totalRate_le {m₁ m₂ L t Q R ε : ℝ}
  {S : Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0)
  (ht : 0 < t) (p i : Fin 3 → ℤ) (hQ : 2 * (2 * Real.pi / L) ≤ Q)
  (hKQ : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ Q)
  (hS : PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L) Q S) (hR : 2 * (2 * Real.pi / L) ≤ R)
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
  have B :=
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ L g t p i S);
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

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost`

**Decay of the coherent cost.** The near term involves log t in
place of t. The distant transfers still require ε²tQ⁵ to vanish.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost {m₁ m₂ v D : ℝ} {L t Q ε : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} {S : ℕ → Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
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
  (hnear :
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0))
  (hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n))
  (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
        (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ (L n) g (t n) (p n) (i n) (S n)))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_zero_iff`

**Sharpness for the coherent bound.** If Q dominates log t, the
energy projection makes ε²tQ⁵ → 0 necessary as well as sufficient for
the actual coherent cost to vanish. This cost is an upper estimate
for the squared remainder in the scaled rate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_zero_iff {m₁ m₂ v D : ℝ} {L t Q ε : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} {S : ℕ → Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {g : ℝ}
  (hg : g ≠ 0) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖)
      Filter.atTop (nhds v))
  (hlog : Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds 0))
  (hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n))
  (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
  Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
          (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ (L n) g (t n) (p n) (i n)
            (S n)))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hg : g ≠ 0`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hlog : Filter.Tendsto (fun n => Real.log (t n) / Q n) Filter.atTop (nhds 0)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_coherent_of_count`

**Joint limit for general sets of transfers.** The incident speed
can approach any finite limit. Extra transfers beyond Q have arbitrary
locations subject only to the bound on the number of sites.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_coherent_of_count {m₁ m₂ v D : ℝ}
  {L t Q ε : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ} {S : ℕ → Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (a : ℝ) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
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
  (hnear :
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0))
  (hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n))
  (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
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
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_cube_bounds`

The rounded cube covers all transfers through Q. The normalised
count, including the origin once, is eventually at most 1 + 1/π³.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_cube_bounds {L Q : ℕ → ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop) :
  have S := fun n => PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n);
  (∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)) ∧
    ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ (1 / Real.pi) ^ 3 + 1
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_coherent`

**Exact coefficient in the rounded cube.** Both time and cut-off
can be chosen independently, subject to the mesh and coupling conditions.
The scale ε may change sign along the sequence.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_coherent {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ}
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
  (hnear :
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0))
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
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`
