# Cost of the phase estimate for a growing box

Module `PhyslibColdAtoms.Mixtures.PhaseBudget`, source [`PhyslibColdAtoms/Mixtures/PhaseBudget.lean`](../../../PhyslibColdAtoms/Mixtures/PhaseBudget.lean).

## Overview

For transfers through a fixed radius R the first phase integral up
to time s has norm at most s. Averaging this estimate over 0 ≤ s ≤ t
gives t/2. Outside this radius the energy gap grows quadratically with
the transfer length. The integral divided by ħ is then bounded by 8μ/ħ²
times the inverse squared length, where μ is the reduced mass.

At most 26m² lattice sites lie on the boundary of the cube of integer
radius m ≥ 1. Summing the inverse squares to the cut-off Q therefore
costs a term linear in Q after division by volume. Sites beyond the
cut-off also cost at most a linear term when their count is controlled.
Squaring the combined state bound leaves two scales to check, ε²t³Q³
and ε²tQ⁵.

## Key results

* `phaseSumBound` combines the near and distant contributions.
* `phaseCostBound_grow` gives quadratic decay when time and cut-off grow
  by r, the box side by r³ and the coupling shrinks by r⁴.
* `tendsto_phaseCostBound` gives sufficient conditions for the cost to vanish.
* `tendsto_phaseCostBound_zero_iff` shows when both conditions are necessary
  for this scalar bound.

## Hypotheses

In the application take R at least four times the incident relative wave
number and D an upper bound on the number of transfer labels, including
zero, divided by (LQ)³. The limit takes L, t and Q to infinity. The
equivalence assumes positive μ, R and D and nonzero reference coupling g.
It gives no lower bound on the actual error of the evolution.

### `PhyslibColdAtoms.Mixtures.Contact.phaseSumBound`

Bound per unit volume on the average sum of phase integral norms divided by ħ.
The terms proportional to t and Q treat transfers through R and beyond R,
respectively. The term D accounts for sites beyond Q.

```lean
def PhyslibColdAtoms.Mixtures.Contact.phaseSumBound (μ L t Q R D : ℝ) : ℝ
```

Definition:

```lean
def phaseSumBound (μ L t Q R D : ℝ) : ℝ :=
  t * ((R / π + 3 / L) ^ 3 / (2 * ℏ)) +
    Q * (8 * μ / ℏ ^ 2 * (26 * (1 + 2 * π / (L * Q)) / (2 * π) ^ 3 + D))
```

### `PhyslibColdAtoms.Mixtures.Contact.phaseCostBound`

Upper bound on the squared state error after scaling the rate
by the volume and dividing by the squared coupling scale ε².

```lean
def PhyslibColdAtoms.Mixtures.Contact.phaseCostBound (μ L t Q R D g ε : ℝ) : ℝ
```

Definition:

```lean
def phaseCostBound (μ L t Q R D g ε : ℝ) : ℝ :=
  ε ^ 2 * t * Q ^ 3 * (g ^ 4 / ℏ ^ 2 * D * phaseSumBound μ L t Q R D ^ 2)
```

### `PhyslibColdAtoms.Mixtures.Contact.phaseCostBound_grow`

**Finite bound for simultaneous growth.** Both contributions to the
phase sum increase by at most r. Scaling the coupling by 1/r⁴ then makes
the squared cost at most its initial value divided by r².

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseCostBound_grow {μ L t Q R D : ℝ} (hμ : 0 < μ) (hL : 0 < L)
  (ht : 0 < t) (hQ : 0 < Q) (hR : 0 < R) (hD : 0 < D) (g c : ℝ) {r : ℝ} (hr : 1 ≤ r) :
  PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ (r ^ 3 * L) (r * t) (r * Q) R D g (c / r ^ 4) ≤
    PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ L t Q R D g c / r ^ 2
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hD : 0 < D`
- `hr : 1 ≤ r`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_phaseCostBound`

**Vanishing cost for independent time and cut-off scales.** The terms
near and far from resonance need only satisfy their respective conditions.
No fixed relation between time and cut-off is assumed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_phaseCostBound {L t Q ε : ℕ → ℝ} (μ R D g : ℝ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n => PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ (L n) (t n) (Q n) R D g (ε n))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_phaseCostBound_zero_iff`

**Sharpness for the scalar estimate.** With all coefficients positive
and g nonzero, the cost tends to zero exactly when both ε²t³Q³ and ε²tQ⁵
tend to zero. The error in the collision rate may vanish more generally.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_phaseCostBound_zero_iff {L t Q ε : ℕ → ℝ} {μ R D g : ℝ}
  (hμ : 0 < μ) (hR : 0 < R) (hD : 0 < D) (hg : g ≠ 0)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop) :
  Filter.Tendsto
      (fun n => PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ (L n) (t n) (Q n) R D g (ε n))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n ^ 2 * t n ^ 3 * Q n ^ 3) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)
```

Hypotheses:

- `hμ : 0 < μ`
- `hR : 0 < R`
- `hD : 0 < D`
- `hg : g ≠ 0`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
