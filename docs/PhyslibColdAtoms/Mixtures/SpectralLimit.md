# The exact collision coefficient from a bounded energy interval

Module `PhyslibColdAtoms.Mixtures.SpectralLimit`, source [`PhyslibColdAtoms/Mixtures/SpectralLimit.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralLimit.lean).

## Overview

Projection onto the spectrum of the interacting Hamiltonian retains
oscillation in the outer time integral of the Dyson error. It is enough
to bound the shifted phase sum in a fixed interval about the incident
energy. There it is at most a constant times L³(Q + log t). Outside
the interval, the squared phase sum at a fixed shorter time costs only
a constant times L³.

Consequently the squared state error in units of the scaled rate is
bounded by a constant times ε²(Q + log t)² + 1/t. This tends to zero
whenever ε(Q + log t) tends to zero. The leading finite-box rate then
gives the coefficient 4πa²v for the exact evolution.

## Key results

* `eventually_pairErrorCost_le` gives two bounds with fixed constants.
* `tendsto_pairErrorCost` shows decay using only the estimate on a
  bounded interval of shifts.
* `tendsto_exactRate_spectral_of_count` gives the exact coefficient for
  general transfer sets, and `tendsto_exactRate_spectral` for cubes.

## Hypotheses

Take positive masses and a real contact coupling εg. The side L, time t
and cut-off Q tend to infinity with t²/L → 0. The relative speed tends
to v, which may be zero. The number of sites including zero divided by
(LQ)³ stays bounded. The scale ε is eventually nonzero and satisfies
ε(Q + log t) → 0. For the exact rate, cover every nonzero transfer
through Q and take g = 2πℏ²a/μ with reduced mass μ. These conditions
are sufficient. They give no necessity claim about the true error and
exclude fixed nonzero coupling.

### `PhyslibColdAtoms.Mixtures.Contact.eventually_pairErrorCost_le`

**Two uniform error estimates.** Both bounds hold with the same
constants M and C. In the second, take τ = ℏ so the exact gap window
has half-width 2. The term from its complement is independent of Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_pairErrorCost_le {m₁ m₂ v D : ℝ} {L t Q ε : ℕ → ℝ}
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
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0))
  (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
  ∃ M N C,
    0 < M ∧
      0 < N ∧
        0 < C ∧
          ∀ᶠ (n : ℕ) in Filter.atTop,
            have E :=
              PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ (L n) g (t n) (ε n) (p n) (i n)
                (S n);
            E ≤
                PhyslibColdAtoms.Mixtures.Contact.spectralCostBound (L n) (t n) (Q n) (ε n) g M C
                  D ∧
              E ≤ 36 * (ε n * (C * (Q n + Real.log (t n)))) ^ 2 * g ^ 4 * M + 121 * g ^ 2 * N / t n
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
- `hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_pairErrorCost`

**Decay of the true squared state error in rate units.**
The transfers need not cover a ball for this estimate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_pairErrorCost {m₁ m₂ v D : ℝ} {L t Q ε : ℕ → ℝ}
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
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0))
  (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Mixtures.Contact.pairErrorCost m₁ m₂ (L n) g (t n) (ε n) (p n) (i n) (S n))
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
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_spectral_of_count`

**Exact collision coefficient.** The cardinality condition permits
additional transfers at arbitrary distances. The incident site is
included exactly once, whether or not S contains zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_spectral_of_count {m₁ m₂ v D : ℝ}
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
  (hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0))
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
- `hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_spectral`

**Exact coefficient in the rounded cube.** Both time and cut-off
can be chosen independently, subject to the mesh and coupling conditions.
The scale ε may change sign along the sequence.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_spectral {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ}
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
  (hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)) :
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
- `hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)`
