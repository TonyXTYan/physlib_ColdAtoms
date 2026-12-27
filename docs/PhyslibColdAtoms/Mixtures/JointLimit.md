# A joint limit for the collision coefficient

Module `PhyslibColdAtoms.Mixtures.JointLimit`, source [`PhyslibColdAtoms/Mixtures/JointLimit.lean`](../../../PhyslibColdAtoms/Mixtures/JointLimit.lean).

## Overview

A sequence of finite Hamiltonians can approach the golden-rule coefficient
4πa²v while the observation time, box side and transfer cut-off grow together.
The incident labels may vary. Only their relative speed has to tend to v.

Two scale conditions control different errors. First, t²/L tends to zero.
The oscillations of the leading probability then vary slowly enough within
one reciprocal cell after division by time. A fixed integration radius
eventually contains the incident wave numbers with room to spare. Outside
it, the inverse fourth power bound is independent of time.

Second, ε²L³t³Q¹² tends to zero. For a cube of transfer indices this makes
the perturbation cost vanish. Thus the rate from exact unitary evolution
at coupling εg, multiplied by L³ and divided by ε², has the same limit as
the leading coefficient at the reference coupling g.

## Key results

* `tendsto_rateErrors` makes the cut-off, lattice and time errors vanish.
* `tendsto_finiteRate_joint` takes the joint limit of the leading sum.
* `tendsto_exactRate_joint` obtains the coefficient from exact finite evolutions.

## Hypotheses

Use one atom of each species with positive masses, free plane waves in a
periodic cube and a real contact coupling g = 2πℏ²a/μ. The side L, time t
and transfer cut-off Q tend to infinity. For the leading sum any finite set
containing every nonzero transfer through Q suffices. The exact result uses
the full cube and eventually nonzero ε of either sign. The scale conditions
are sufficient. This gives no long-time limit at fixed nonzero coupling.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_rateErrors`

**Simultaneous box, cut-off and time limits.** For a fixed integration
radius and a converging incident wave number, the three leading error terms
vanish if t, L and Q tend to infinity with t²/L tending to zero. The use of
these expressions as error bounds also requires the geometric hypotheses
on the cut-off and integration radius.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_rateErrors {L Q t : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} {k : ℝ} (μ g R : ℝ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hk : Filter.Tendsto (fun n => ‖K n‖) Filter.atTop (nhds k)) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g (t n) (Q n) +
          PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ (K n) g (t n)
            (2 * Real.pi / L n) R +
        PhyslibColdAtoms.Mixtures.Contact.timeError μ g (t n))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hk : Filter.Tendsto (fun n => ‖K n‖) Filter.atTop (nhds k)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate_joint`

**Joint limit of the leading rate.** The incident relative speed may
approach any finite value, including zero. Eventually every nonzero transfer
through Q must be present, with no restriction on additional sites.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_finiteRate_joint {m₁ m₂ v : ℝ} {L t Q : ℕ → ℝ}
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
  Filter.Tendsto
    (fun n =>
      L n ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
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
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_joint`

**Golden rule from one sequence of exact finite systems.** Along the same
sequence let L, t and Q grow, choose eventually nonzero ε and require both
t²/L and ε²L³t³Q¹² to vanish. If the incident relative speed tends to v, the
scaled exact collision coefficient for the cube of modes tends to 4πa²v.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_joint {m₁ m₂ v : ℝ} {L t Q ε : ℕ → ℝ}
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
  (hweak : Filter.Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) Filter.atTop (nhds 0)) :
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
- `hweak : Filter.Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) Filter.atTop (nhds 0)`
