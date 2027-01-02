# Collision rates along a sequence of growing periodic boxes

Module `PhyslibColdAtoms.Mixtures.GrowingBoxes`, source [`PhyslibColdAtoms/Mixtures/GrowingBoxes.lean`](../../../PhyslibColdAtoms/Mixtures/GrowingBoxes.lean).

## Overview

Start with a cube of side L and an observation time t. Multiply both incoming
mode labels and the side length by n³ to keep the incident velocities fixed.
Observe the pair for time nt and retain the cube of transfer labels covering
the ball of radius nQ. For the finite error estimate the initial spacing and
incident relative wave vector determine Q.

The radius used to estimate variation inside the cells stays at Q. The slope
bound increases by at most n³ and the lattice spacing decreases by the same
factor. Division by the observation time gives a spatial error of order 1/n.
The continuum time error is of order 1/√n.

Keeping the free phases gives the sufficient condition n³ε → 0.
The two bounds that discard the phases use n⁶ε → 0 for the incoming
ket and n¹²ε → 0 for the full operator norm. Taking ε = c/n⁴ with c
nonzero gives an explicit sequence. The cost falls at least as fast as 1/n²,
so the full error bound is of order 1/√n for fixed incident velocities.
One can also prescribe two arbitrary velocities and round to the nearest
available modes in each new box.

## Key results

* `spatialError_grow` bounds the combined cost of the cut-off and lattice spacing.
* `finiteRate_grow_le` compares the finite sum with the collision coefficient.
* `tendsto_growing_finiteRate` takes a single limit of finite sums.
* `exactRate_phase_grow_le` bounds the scaled error at ε = c/n⁴.
* `exactRate_phase_grow_sqrt_le` gives a single constant times 1/√n.
* `tendsto_phaseCostBound_cubic_iff` identifies the threshold for the scalar bound.
* `tendsto_exactRate_phase_cubic` gives the exact coefficient for n³ε → 0.
* `tendsto_phase_velocities_rpow` gives a sequence for any two velocities
  and any real power greater than three.
* `exactRate_incoming_grow_le` bounds the scaled error at ε = c/n⁷.
* `tendsto_exactRate_incoming_cubic` gives the exact coefficient for n⁶ε → 0.
* `tendsto_incoming_velocities` constructs a sequence for any two velocities.
* `exactRate_grow_le`, `tendsto_exactRate_cubic` and `tendsto_collision_velocities`
  also give the estimates and limits with the smaller coupling scales.

## Hypotheses

The two masses, initial side length and initial observation time are positive.
There is one atom of each species with a real scattering length. Each finite
error bound uses Q = 2h + 4‖K‖ with h and K from the original box. For the
asymptotic exact result any positive initial Q suffices. The coupling scale
must eventually be nonzero. All limits concern the coefficient after
multiplication by volume and, for exact rates, division by ε².

### `PhyslibColdAtoms.Mixtures.Contact.spatialError_grow`

At time `rt`, use spacing `h/r³`, transfer cut-off `rQ` and a fixed
integration radius `Q`. For `r ≥ 1` the combined spatial error bound is at
most its initial value divided by `r`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spatialError_grow {μ t h Q r : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g : ℝ) (ht : 0 < t) (hh : 0 < h) (hQ : 0 < Q)
  (hr : 1 ≤ r) :
  PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g (r * t) (r * Q) +
      PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g (r * t) (h / r ^ 3) Q ≤
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q) /
      r
```

Hypotheses:

- `hμ : 0 < μ`
- `ht : 0 < t`
- `hh : 0 < h`
- `hQ : 0 < Q`
- `hr : 1 ≤ r`

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_grow_le`

**Finite collision coefficient with simultaneous growth.** Increase time
and cut-off by n, the side and incoming integer labels by n³. The bound
separates the spatial error from the finite-time continuum error.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_grow_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) {n : ℕ} (hn : 0 < n) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have N := n ^ 3;
  have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
  |(↑N * L) ^ 3 *
          PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (↑N * L) g (↑n * t) (N • p) (N • i) S -
        4 * Real.pi * a ^ 2 *
          ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
              PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖| ≤
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
          PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q) /
        ↑n +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t / √↑n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_growing_finiteRate`

**Single limit of leading rates in finite boxes.** With the incident
velocities fixed and time, cut-off and box size increasing together, the
volume times the leading rate tends to `4πa²` times the relative speed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_growing_finiteRate {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) :
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have N := n ^ 3;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
      (↑N * L) ^ 3 *
        PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (↑N * L) g (↑n * t) (N • p) (N • i) S)
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`

## Exact evolution at weak coupling

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_phase_grow_le`

**Finite error with the phases retained.** With time nt, side n³L,
cut-off nQ and coupling scale c/n⁴ the cost bound B falls as 1/n².
The bound D on the normalised count already holds at n = 1. The
initial radius Q is used to separate near and distant transfers.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_phase_grow_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ}
  (hn : 0 < n) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have N := n ^ 3;
  have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
  have ε := c / ↑n ^ 4;
  have A :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  have E :=
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
          PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q) /
        ↑n +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t / √↑n;
  have D := (1 / Real.pi + 3 / (L * Q)) ^ 3;
  have B := PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ L t Q Q D g c / ↑n ^ 2;
  |(↑N * L) ^ 3 *
          (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (↑N * L) (ε * g) (↑n * t) (N • p)
              (N • i) S /
            ε ^ 2) -
        A| ≤
    2 * √((A + E) * B) + B + E
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hc : c ≠ 0`
- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_phase_grow_sqrt_le`

**A single error constant for all box sizes.** Use the initial
spatial and time bounds E and the initial squared cost bound B. Even
when the limiting relative speed vanishes, the error for ε = c/n⁴
is at most this explicit constant divided by √n.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_phase_grow_sqrt_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ}
  (hn : 0 < n) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have N := n ^ 3;
  have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
  have ε := c / ↑n ^ 4;
  have A :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  have E :=
    PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t;
  have D := (1 / Real.pi + 3 / (L * Q)) ^ 3;
  have B := PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ L t Q Q D g c;
  |(↑N * L) ^ 3 *
          (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (↑N * L) (ε * g) (↑n * t) (N • p)
              (N • i) S /
            ε ^ 2) -
        A| ≤
    (2 * √((A + E) * B) + B + E) / √↑n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hc : c ≠ 0`
- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_incoming_grow_le`

**Finite error with the incoming-state estimate.** Scale the coupling
by c/n⁷ and keep both incident velocities fixed. The explicit bound has
a leading error E and a cost B that falls as 1/n². It requires no finite
sum or operator norm.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_incoming_grow_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ}
  (hn : 0 < n) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have N := n ^ 3;
  have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
  have ε := c / ↑n ^ 7;
  have A :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  have E :=
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
          PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q) /
        ↑n +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t / √↑n;
  have B := PhyslibColdAtoms.Mixtures.Contact.incomingCubeBound L t Q g c / ↑n ^ 2;
  |(↑N * L) ^ 3 *
          (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (↑N * L) (ε * g) (↑n * t) (N • p)
              (N • i) S /
            ε ^ 2) -
        A| ≤
    2 * √((A + E) * B) + B + E
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hc : c ≠ 0`
- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_grow_le`

**Finite error along the joint limit.** With fixed incident velocities,
use the coupling scale c/n¹³. The leading error bound E has a term
in 1/n and a term in 1/√n. The cost bound B is proportional to 1/n². The bound uses
only the starting parameters and n, without a finite sum or operator norm.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_grow_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (a : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  have h := 2 * Real.pi / L;
  have Q := 2 * h + 4 * ‖K‖;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have N := n ^ 3;
  have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / (↑N * L)) (↑n * Q);
  have ε := c / ↑n ^ 13;
  have A :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  have E :=
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
          PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h Q) /
        ↑n +
      PhyslibColdAtoms.Mixtures.Contact.timeError μ g t / √↑n;
  have B := PhyslibColdAtoms.Mixtures.Contact.cubeCostBound L t Q g c / ↑n ^ 2;
  |(↑N * L) ^ 3 *
          (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (↑N * L) (ε * g) (↑n * t) (N • p)
              (N • i) S /
            ε ^ 2) -
        A| ≤
    2 * √((A + E) * B) + B + E
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hc : c ≠ 0`
- `hn : 0 < n`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_phaseCostBound_cubic_iff`

**Threshold for the explicit cost bound in cubic boxes.** For
positive initial parameters and nonzero reference coupling the scalar
estimate tends to zero exactly when n³ε tends to zero. In particular
the estimate does not vanish for ε = c/n³ with c nonzero. This gives
no lower bound on the actual collision error.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_phaseCostBound_cubic_iff {μ L t Q R D g : ℝ} {ε : ℕ → ℝ}
  (hμ : 0 < μ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) (hR : 0 < R) (hD : 0 < D) (hg : g ≠ 0) :
  Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Mixtures.Contact.phaseCostBound μ (↑n ^ 3 * L) (↑n * t) (↑n * Q) R D g
          (ε n))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ↑n ^ 3 * ε n) Filter.atTop (nhds 0)
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hD : 0 < D`
- `hg : g ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_phase_cubic`

**Cubic growth with cancellation.** At side n³L, time nt and
cut-off nQ the mesh condition is proportional to 1/n and both
perturbation scales are proportional to (n³ε)².

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_phase_cubic {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) {p i : ℕ → Fin 3 → ℤ} {v : ℝ}
  {ε : ℕ → ℝ}
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (↑n ^ 3 * L) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (↑n ^ 3 * L) (i n)‖)
      Filter.atTop (nhds v))
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hweak : Filter.Tendsto (fun n => ↑n ^ 3 * ε n) Filter.atTop (nhds 0)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε n * g) (↑n * t) (p n) (i n) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * v))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (↑n ^ 3 * L) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (↑n ^ 3 * L) (i n)‖) Filter.atTop (nhds v)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hweak : Filter.Tendsto (fun n => ↑n ^ 3 * ε n) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_incoming_cubic`

**Simultaneous scaling for one incoming plane wave.** With side
n³L, time nt and cut-off nQ, the two scale conditions reduce to the
decay of 1/n and (n⁶ε)². The relative speed may approach any limit.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_incoming_cubic {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) {p i : ℕ → Fin 3 → ℤ} {v : ℝ}
  {ε : ℕ → ℝ}
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (↑n ^ 3 * L) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (↑n ^ 3 * L) (i n)‖)
      Filter.atTop (nhds v))
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hweak : Filter.Tendsto (fun n => ↑n ^ 6 * ε n) Filter.atTop (nhds 0)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε n * g) (↑n * t) (p n) (i n) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * v))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (↑n ^ 3 * L) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (↑n ^ 3 * L) (i n)‖) Filter.atTop (nhds v)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hweak : Filter.Tendsto (fun n => ↑n ^ 6 * ε n) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_cubic`

**Simultaneous scaling.** Use side n³L, time nt and transfer cut-off nQ.
The mesh condition is then proportional to 1/n and the perturbation scale
is proportional to (n¹²ε)². Any incident labels with a limiting relative
speed are allowed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_cubic {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q) {p i : ℕ → Fin 3 → ℤ} {v : ℝ}
  {ε : ℕ → ℝ}
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (↑n ^ 3 * L) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (↑n ^ 3 * L) (i n)‖)
      Filter.atTop (nhds v))
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hweak : Filter.Tendsto (fun n => ↑n ^ 12 * ε n) Filter.atTop (nhds 0)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε n * g) (↑n * t) (p n) (i n) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * v))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (↑n ^ 3 * L) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (↑n ^ 3 * L) (i n)‖) Filter.atTop (nhds v)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hweak : Filter.Tendsto (fun n => ↑n ^ 12 * ε n) Filter.atTop (nhds 0)`

## Prescribed velocities

### `PhyslibColdAtoms.Mixtures.Contact.velocityLabel`

The plane-wave label obtained by rounding a prescribed velocity to the
nearest point of the allowed velocity lattice.

```lean
def PhyslibColdAtoms.Mixtures.Contact.velocityLabel (m L : ℝ) (v : PhyslibColdAtoms.Scattering.Space3) :
  Fin 3 → ℤ
```

Definition:

```lean
def velocityLabel (m L : ℝ) (v : Space3) : Fin 3 → ℤ :=
  nearest (2 * π * ℏ / L / m) v
```

### `PhyslibColdAtoms.Mixtures.Contact.velocityLabel_error_le`

Rounding changes the incident velocity by at most one lattice spacing.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.velocityLabel_error_le {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Mixtures.Contact.velocity m L
          (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m L v) -
        v‖ ≤
    2 * Real.pi * ↑Constants.ℏ / L / m
```

Hypotheses:

- `hm : 0 < m`
- `hL : 0 < L`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_velocityLabel`

Any prescribed incident velocity is attainable in the large-box limit.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_velocityLabel {m : ℝ} (hm : 0 < m) {L : ℕ → ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop) (v : PhyslibColdAtoms.Scattering.Space3) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Mixtures.Contact.velocity m (L n)
        (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m (L n) v))
    Filter.atTop (nhds v)
```

Hypotheses:

- `hm : 0 < m`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_relativeSpeed`

Rounding each atom's velocity independently recovers the prescribed
relative speed as the common box side tends to infinity.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_relativeSpeed {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  {L : ℕ → ℝ} (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) :
  Filter.Tendsto
    (fun n =>
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ (L n) v₁) -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ (L n) v₂)‖)
    Filter.atTop (nhds ‖v₁ - v₂‖)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_phase_velocities_rpow`

**Real power-law coupling for prescribed velocities.** Rounding
each incident velocity to its nearest mode gives the golden-rule limit
for any real exponent greater than three. The signs of the scattering
length and the constant c are unrestricted, with c nonzero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_phase_velocities_rpow {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℝ} (hc : c ≠ 0) {k : ℝ} (hk : 3 < k) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      have ε := c / ↑n ^ k;
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε * g) (↑n * t)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ l v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ l v₂) S /
          ε ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hc : c ≠ 0`
- `hk : 3 < k`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_phase_velocities_pow`

For natural powers k ≥ 4 the scale c/nᵏ works for any prescribed
velocities, including coincident velocities.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_phase_velocities_pow {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℝ} (hc : c ≠ 0) {k : ℕ} (hk : 3 < k) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      have ε := c / ↑n ^ k;
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε * g) (↑n * t)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ l v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ l v₂) S /
          ε ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hc : c ≠ 0`
- `hk : 3 < k`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_incoming_velocities_pow`

**Prescribed velocities and power-law coupling.** Round both
velocities to available plane waves. For any natural exponent k > 6
the scale c/nᵏ gives the distinguishable cross section times the
prescribed relative speed, including for equal velocities.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_incoming_velocities_pow {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℝ} (hc : c ≠ 0) {k : ℕ} (hk : 6 < k) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      have ε := c / ↑n ^ k;
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε * g) (↑n * t)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ l v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ l v₂) S /
          ε ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hc : c ≠ 0`
- `hk : 6 < k`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_incoming_velocities`

With rounded velocities, the explicit choice ε = c/n⁷ allows
either sign of c and arbitrary positive initial scales.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_incoming_velocities {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℝ} (hc : c ≠ 0) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      have ε := c / ↑n ^ 7;
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε * g) (↑n * t)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ l v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ l v₂) S /
          ε ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_collision_velocities`

**An explicit sequence for arbitrary incident velocities.** Round each
velocity to an available plane wave in a box of side n³L. For time nt,
cut-off nQ and coupling (c/n¹³)g with c nonzero, the scaled exact rate
tends to the distinguishable cross section times the prescribed relative
speed. This includes equal velocities and either sign of c.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_collision_velocities {m₁ m₂ L t Q : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) {c : ℝ} (hc : c ≠ 0) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have l := ↑n ^ 3 * L;
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / l) (↑n * Q);
      have ε := c / ↑n ^ 13;
      l ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ l (ε * g) (↑n * t)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ l v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ l v₂) S /
          ε ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hc : c ≠ 0`
