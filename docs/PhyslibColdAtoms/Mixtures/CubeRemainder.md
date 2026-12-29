# Growth of the interaction norm and the perturbation bound

Module `PhyslibColdAtoms.Mixtures.CubeRemainder`, source [`PhyslibColdAtoms/Mixtures/CubeRemainder.lean`](../../../PhyslibColdAtoms/Mixtures/CubeRemainder.lean).

## Overview

For one pair, the norm of the interaction on the finite sector is the number
of transfer labels, including zero, times |g|/L³. The cube covering transfers
through Q contains about (LQ/π)³ such labels. The volume cancels, leaving a
norm asymptotic to |g|Q³/π³ for nonzero g.

The bound on the error of the state involves the square of this norm.
Squaring that bound and converting to a collision coefficient gives a term
proportional to ε²L³t³Q¹². Its coefficient has a finite limit.

## Key results

* `tendsto_pairNorm_cube` gives the limit of the interaction norm divided by Q³.
* `cubeCost_le` and `cubeCostBound_grow` give finite bounds before taking the limit.
* `tendsto_cubeCost` identifies the limit of the squared remainder bound.
* `tendsto_cubeCost_zero_iff` characterises when this bound tends to zero.

## Hypotheses

Use the full cube of transfer labels, a fixed real reference coupling g and
eventually positive side lengths, cut-offs and observation times. The product
LQ tends to infinity. Both incident mode labels may vary. The equivalence
requires g ≠ 0 and concerns the perturbation bound alone. It gives no lower
bound on the actual error in the dynamics.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_pairNorm_cube`

**Cubic growth with the transfer cut-off.** The leading coefficient of
the norm depends on g and the shape of the set of modes. For a cube the
factor is |g|/π³, independently of the incident modes.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_pairNorm_cube {L Q : ℕ → ℝ} (g : ℝ) (p i : ℕ → Fin 3 → ℤ)
  (hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < Q n)
  (h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Mixtures.Contact.pairNorm (L n) g (p n) (i n)
          (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n)) /
        Q n ^ 3)
    Filter.atTop (nhds (|g| / Real.pi ^ 3))
```

Hypotheses:

- `hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < Q n`
- `h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Mixtures.Contact.perturbationCost_factor`

In the squared remainder term, separate the scale ε²L³t³Q¹² from
the fourth power of the norm divided by Q³. The identity holds for any
finite set, with a positive comparison scale Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.perturbationCost_factor (L g ε : ℝ) {t Q : ℝ} (ht : 0 < t)
  (hQ : 0 < Q) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S) =
    ε ^ 2 * L ^ 3 * t ^ 3 * Q ^ 12 *
      ((PhyslibColdAtoms.Mixtures.Contact.pairNorm L g p i S / Q ^ 3) ^ 4 / (4 * ↑Constants.ℏ ^ 4))
```

Hypotheses:

- `ht : 0 < t`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.Mixtures.Contact.cubeCostBound`

A scalar upper bound on the perturbation cost for a cube of transfer
labels. The term 3/(LQ) allows for rounding the cut-off up to a lattice site.

```lean
def PhyslibColdAtoms.Mixtures.Contact.cubeCostBound (L t Q g ε : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cubeCostBound (L t Q g ε : ℝ) : ℝ :=
  ε ^ 2 * L ^ 3 * t ^ 3 * Q ^ 12 * ((|g| * (1 / π + 3 / (L * Q)) ^ 3) ^ 4 / (4 * ℏ ^ 4))
```

### `PhyslibColdAtoms.Mixtures.Contact.cubeCost_le`

The finite cube estimate is independent of the two incident mode labels.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.cubeCost_le {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (g ε : ℝ) (p i : Fin 3 → ℤ) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i
        (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L) Q)) ≤
    PhyslibColdAtoms.Mixtures.Contact.cubeCostBound L t Q g ε
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`

### `PhyslibColdAtoms.Mixtures.Contact.cubeCostBound_grow`

Increasing time and cut-off by r and the side length by r³, while
reducing the coupling by r¹³, gives at least quadratic decay of the bound.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.cubeCostBound_grow {L t Q : ℝ} (hL : 0 < L) (ht : 0 < t)
  (hQ : 0 < Q) (g c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
  PhyslibColdAtoms.Mixtures.Contact.cubeCostBound (r ^ 3 * L) (r * t) (r * Q) g (c / r ^ 13) ≤
    PhyslibColdAtoms.Mixtures.Contact.cubeCostBound L t Q g c / r ^ 2
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hr : 1 ≤ r`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_cubeCost`

**Limit of the perturbation cost.** If ε²L³t³Q¹² tends to b, the
squared state error bound in the scaled rate tends to b times a known
constant. Taking b = 0 makes the bound vanish.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_cubeCost {L Q t ε : ℕ → ℝ} (g : ℝ) (p i : ℕ → Fin 3 → ℤ)
  (hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
  (h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop) {b : ℝ}
  (hb : Filter.Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) Filter.atTop (nhds b)) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
        (PhyslibColdAtoms.Mixtures.Contact.pairRemainder (L n) g (t n) (p n) (i n)
          (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n))))
    Filter.atTop (nhds (b * ((|g| / Real.pi ^ 3) ^ 4 / (4 * ↑Constants.ℏ ^ 4))))
```

Hypotheses:

- `hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n`
- `h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop`
- `hb : Filter.Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) Filter.atTop (nhds b)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_cubeCost_zero_iff`

**Exact condition for the bound to vanish.** At nonzero reference
coupling, ε²L³t³Q¹² tending to zero is necessary and sufficient for the
perturbation cost to tend to zero. The exact rate could converge under
weaker assumptions.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_cubeCost_zero_iff {L Q t ε : ℕ → ℝ} {g : ℝ} (hg : g ≠ 0)
  (p i : ℕ → Fin 3 → ℤ) (hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n)
  (h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop) :
  Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
          (PhyslibColdAtoms.Mixtures.Contact.pairRemainder (L n) g (t n) (p n) (i n)
            (PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n))))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n ^ 2 * L n ^ 3 * t n ^ 3 * Q n ^ 12) Filter.atTop (nhds 0)
```

Hypotheses:

- `hg : g ≠ 0`
- `hpos : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ 0 < Q n`
- `h : Filter.Tendsto (fun n => L n * Q n) Filter.atTop Filter.atTop`
