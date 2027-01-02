# Uniform convergence of the leading collision rate over a time interval

Module `PhyslibColdAtoms.Mixtures.UniformRate`, source [`PhyslibColdAtoms/Mixtures/UniformRate.lean`](../../../PhyslibColdAtoms/Mixtures/UniformRate.lean).

## Overview

In a growing periodic box the leading collision coefficient approaches
4πa²v, where v is the limiting relative speed. We can choose the observation
time anywhere between two times r and t that both tend to infinity. The
upper endpoint controls the resolution required of the momentum lattice.
The lower endpoint ensures that every observation is at a late time.

For any fixed tolerance, choose a time violating it in each box where
such a time exists. These choices still obey the hypotheses of the joint
limit, so eventually the whole interval satisfies the tolerance.

## Key results

* `tendsto_finiteRate_uniform` gives a common error tolerance throughout the interval.
* `eventually_finiteRate_le` gives an upper bound from log t to t.

## Hypotheses

Use one incident pair, positive masses, free kinetic energies and the
contact coupling g = 2πħ²a/μ. The side L, cut-off Q and times r and t grow
to infinity with r ≤ t eventually and t²/L tending to zero. The relative
speed has a finite limit, possibly zero. The transfer set eventually
covers all nonzero transfers through Q. Additional sites are unrestricted.
This result concerns the leading rate at the reference coupling g.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate_uniform`

**Uniform joint limit of the leading rate.** For every positive
tolerance, eventually every observation time in the growing interval
has scaled leading rate within that tolerance of 4πa²v.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate_uniform {m₁ m₂ v : ℝ} {L t Q r : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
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
  (hr : Filter.Tendsto r Filter.atTop Filter.atTop) (hrt : ∀ᶠ (n : ℕ) in Filter.atTop, r n ≤ t n)
  {«δ» : ℝ} (hδ : 0 < «δ») :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ s ∈ Set.Icc (r n) (t n),
      |L n ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g s (p n) (i n) (S n) -
            4 * Real.pi * a ^ 2 * v| <
        «δ»
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hr : Filter.Tendsto r Filter.atTop Filter.atTop`
- `hrt : ∀ᶠ (n : ℕ) in Filter.atTop, r n ≤ t n`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_finiteRate_le`

**A uniform upper bound at late times.** Once the box is large enough,
the whole interval from log t to t has leading coefficient at most 4πa²v + 1.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_finiteRate_le {m₁ m₂ v : ℝ} {L t Q : ℕ → ℝ}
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
  {S : ℕ → Finset (Fin 3 → ℤ)}
  (hS :
    ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ s ∈ Set.Icc (Real.log (t n)) (t n),
      L n ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g s (p n) (i n) (S n) ≤
        4 * Real.pi * a ^ 2 * v + 1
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
