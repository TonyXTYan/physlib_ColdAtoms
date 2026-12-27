# Cost of the remainder for one incident pair

Module `PhyslibColdAtoms.Mixtures.IncomingCost`, source [`PhyslibColdAtoms/Mixtures/IncomingCost.lean`](../../../PhyslibColdAtoms/Mixtures/IncomingCost.lean).

## Overview

Let d count the allowed transfers, including zero once. For a single incoming
mode the state remainder estimate uses one factor of the interaction acting
on that mode. This divides the estimate based on the full interaction norm
by √d and its squared contribution to the collision coefficient by d.

For a cube covering transfers through Q, the count d grows as (LQ/π)³.
Dividing the squared contribution by d removes the volume factor L³ and
reduces the power of the cut-off from twelve to nine.

## Key results

* `incomingCost_eq` compares the two costs for any finite set of transfers.
* `incomingCost_factor` separates the scale ε²t³Q⁹ from the density of labels.
* `incomingCost_le_of_subset` and `incomingCube_le` give finite bounds.
* `incomingCubeBound_grow` gives quadratic decay when ε scales as 1/r⁷.
* `tendsto_incomingCost` evaluates the limit for cubes.
* `tendsto_incomingCost_zero_iff` characterises when the cost tends to zero.

## Hypotheses

The finite upper bound assumes positive L, t and Q and applies to any subset
of the cube. For the full cube limit these parameters are eventually positive
and LQ tends to infinity. The reference coupling g is fixed and
the incident labels may vary. The equivalence requires g ≠ 0 and applies to
the squared remainder bound alone. It gives no lower bound on the actual
error in the collision coefficient.

### `PhyslibColdAtoms.Mixtures.Contact.incomingCost_eq`

**Reduction by the number of labels.** For any finite set, the squared
remainder cost for one incident pair is the full norm cost divided by the
number of transfer labels, including zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingCost_eq (L g t ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S) =
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
        (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S) /
      ↑(insert 0 S).card
```

### `PhyslibColdAtoms.Mixtures.Contact.incomingCost_factor`

**Exact dependence on the transfer count.** For a positive comparison
scale Q the cost factors into ε²t³Q⁹ times a constant times the cube of the
number of labels per (LQ)³.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingCost_factor {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t)
  (hQ : 0 < Q) (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S) =
    ε ^ 2 * t ^ 3 * Q ^ 9 *
      (g ^ 4 * (↑(insert 0 S).card / (L * Q) ^ 3) ^ 3 / (4 * ↑Constants.ℏ ^ 4))
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound`

Upper bound for the squared remainder cost, allowing for the rounding
of the cube endpoints to integer labels.

```lean
def PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound (L t Q g ε : ℝ) : ℝ
```

Definition:

```lean
noncomputable def incomingCubeBound (L t Q g ε : ℝ) : ℝ :=
  ε ^ 2 * t ^ 3 * Q ^ 9 * (g ^ 4 * (1 / π + 3 / (L * Q)) ^ 9 / (4 * ℏ ^ 4))
```

### `PhyslibColdAtoms.Mixtures.Contact.incomingCost_le_of_subset`

**Finite transfer sets inside a cube.** The full cube bounds the cost
even if the retained set omits some transfers or excludes the origin.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingCost_le_of_subset {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t)
  (hQ : 0 < Q) (g ε : ℝ) (p i : Fin 3 → ℤ) {S : Finset (Fin 3 → ℤ)}
  (hS : S ⊆ PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S) ≤
    PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound L t Q g ε
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hS : S ⊆ PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q`

### `PhyslibColdAtoms.Mixtures.Contact.incomingCube_le`

The bound for a full cube is independent of the two incident labels.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingCube_le {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (g ε : ℝ) (p i : Fin 3 → ℤ) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i
        (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q)) ≤
    PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound L t Q g ε
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound_grow`

Increasing time and cut-off by r and the side length by r³ while
dividing the coupling by r⁷ gives at least quadratic decay of the bound.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound_grow {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t)
  (hQ : 0 < Q) (g c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
  PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound (r ^ 3 * L) (r * t) (r * Q) g (c / r ^ 7) ≤
    PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound L t Q g c / r ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hr : 1 ≤ r`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_incomingCost`

**Limit for a cube of transfers.** When ε²t³Q⁹ tends to b, the squared
remainder cost tends to b times a constant independent of the incident modes.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_incomingCost {L Q t ε : ℕ → ℝ} (g : ℝ)
  (p i : ℕ → Fin 3 → ℤ) (hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
  (h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop) {b : ℝ}
  (hb : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds b)) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
        (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder (L n) g (t n) (p n) (i n)
          (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n))))
    Filter.atTop (nhds (b * (g ^ 4 * (1 / Real.pi) ^ 9 / (4 * ↑Constants.ℏ ^ 4))))
```

Hypotheses:

- `hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n`
- `h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop`
- `hb : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds b)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_incomingCost_zero_iff`

At nonzero reference coupling, ε²t³Q⁹ tending to zero is necessary
and sufficient for the squared remainder cost to vanish.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_incomingCost_zero_iff {L Q t ε : ℕ → ℝ} {g : ℝ}
  (hg : g ≠ 0) (p i : ℕ → Fin 3 → ℤ)
  (hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
  (h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop) :
  Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
          (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder (L n) g (t n) (p n) (i n)
            (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n))))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 9) Filter.atTop (nhds 0)
```

Hypotheses:

- `hg : g ≠ 0`
- `hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n`
- `h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop`
