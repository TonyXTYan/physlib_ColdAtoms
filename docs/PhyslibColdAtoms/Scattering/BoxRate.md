# Taking the large-box limit of the leading collision rate

Module `PhyslibColdAtoms.Scattering.BoxRate`, source [`PhyslibColdAtoms/Scattering/BoxRate.lean`](../../../PhyslibColdAtoms/Scattering/BoxRate.lean).

## Overview

Fix the incoming relative wave vector K. A transfer Q changes it to K + Q.
The leading probability oscillates with the new energy. At large transfer
it is bounded by a constant times 1/‖Q‖⁴, which is integrable in three dimensions.
This allows summation over the reciprocal lattice and passage to the continuum
for each fixed observation time.

The matrix element is g/L³. Squaring it gives L⁻⁶ and the number of final modes
is proportional to L³. Multiply the per-pair rate by L³ to obtain a finite
rate coefficient. In the large-box limit the measure becomes d³Q/(2π)³.
Taking the long-time limit next gives 4πa² times the relative speed.

## Key results

* `summable_probabilities` proves summability over all nonzero transfers.
* `tendsto_boxRate` passes to the continuum at fixed time.
* `tendsto_box_collision` takes the limits in order, with no exchange of limits.

## Hypotheses

The calculation uses the leading perturbative probabilities for one distinguishable
pair with a constant contact interaction in a periodic cube. The sum includes
every nonzero integer transfer. The incident wave vector is held fixed as the
box grows. In a physical box its two initial plane waves must be available.
No convergence of exact many-body propagators is asserted.

### `PhyslibColdAtoms.Scattering.RelativeStates.probability`

The outgoing mode for a transfer Q has wave vector K + Q.
The real parameter z is the contact matrix element.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.probability (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (z t : ℝ) (Q : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def probability (μ : ℝ) (K : Space3) (z t : ℝ) (Q : Space3) : ℝ :=
  modeProbability μ (kinetic μ ‖K‖) (fun _ => z) t ‖K + Q‖
```

### `PhyslibColdAtoms.Scattering.RelativeStates.probability_eq`

The transfer changes the relative kinetic energy by the gap in the first-order formula.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.probability_eq (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (z t : ℝ) (Q : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.RelativeStates.probability μ K z t Q =
    PhyslibQuantumMechanics.Dynamics.Transitions.firstProbability (↑Constants.ℏ) t
      (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K + Q‖ - PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖)
      (z ^ 2)
```

### `PhyslibColdAtoms.Scattering.RelativeStates.probability_gap_le`

Multiplication by the squared energy gap cancels the denominator in the
transition probability. The resulting bound is uniform in the observation time.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.probability_gap_le (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (z t : ℝ) (Q : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K + Q‖ - PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) ^ 2 *
      ‖PhyslibColdAtoms.Scattering.RelativeStates.probability μ K z t Q‖ ≤
    4 * z ^ 2
```

### `PhyslibColdAtoms.Scattering.RelativeStates.summable_probabilities`

**The sum over outgoing modes converges.** In particular its value is
the limit of sums over finite sets of nonzero transfers.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.summable_probabilities {μ : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (z t : ℝ) {h : ℝ} (hh : 0 < h) :
  Summable
    (PhyslibColdAtoms.BoxSum.transfer
      (PhyslibColdAtoms.Scattering.RelativeStates.probability μ K z t) h)
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`

### `PhyslibColdAtoms.Scattering.RelativeStates.boxRate`

The leading per-pair rate in the periodic cube of side L, summing over all
transfers Q = 2πn/L except the incident channel n = 0.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.boxRate (μ : ℝ) (K : PhyslibColdAtoms.Scattering.Space3)
  (g L t : ℝ) : ℝ
```

Definition:

```lean
def boxRate (μ : ℝ) (K : Space3) (g L t : ℝ) : ℝ :=
  (∑' n, transfer (probability μ K (g / L ^ 3) t) (2 * π / L) n) / t
```

### `PhyslibColdAtoms.Scattering.RelativeStates.transfer_volume`

A matrix element g/L³ contributes a factor L⁻⁶ to every transfer probability,
including the convention that the incident channel contributes zero.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.transfer_volume (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t L : ℝ) (n : Fin 3 → ℤ) :
  PhyslibColdAtoms.BoxSum.transfer
      (PhyslibColdAtoms.Scattering.RelativeStates.probability μ K (g / L ^ 3) t) (2 * Real.pi / L)
      n =
    (L ^ 3)⁻¹ ^ 2 *
      PhyslibColdAtoms.BoxSum.transfer
        (PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t) (2 * Real.pi / L) n
```

### `PhyslibColdAtoms.Scattering.RelativeStates.boxRate_eq`

Squaring g/L³ and grouping the volume factors produces exactly the
reciprocal cell volume (2π/L)³ and the factor 1/(2π)³.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.boxRate_eq {L : ℝ} (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t : ℝ) (hL : 0 < L) :
  L ^ 3 * PhyslibColdAtoms.Scattering.RelativeStates.boxRate μ K g L t =
    1 / (2 * Real.pi) ^ 3 *
        ((2 * Real.pi / L) ^ 3 *
          ∑' (n : Fin 3 → ℤ),
            PhyslibColdAtoms.BoxSum.transfer
              (PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t) (2 * Real.pi / L)
              n) /
      t
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibColdAtoms.Scattering.RelativeStates.integral_probability`

Integration over transfers gives the same total probability as integration
over outgoing wave vectors, by translation through K.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.integral_probability (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t : ℝ) :
  ∫ (Q : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t Q =
    ∫ (Q : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.RelativeStates.modeProbability μ
        (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) (fun x => ↑g) t ‖Q‖
```

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_boxRate`

**Large box at fixed time.** The volume times the leading rate tends to
the continuum rate evaluated at unit volume. The incident vector K is fixed.
No high-energy cut-off or isotropy in the transfer variable is needed.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_boxRate {μ : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t : ℝ) :
  Filter.Tendsto (fun L => L ^ 3 * PhyslibColdAtoms.Scattering.RelativeStates.boxRate μ K g L t)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Scattering.RelativeStates.rate μ 1
        (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) (fun x => ↑g) t))
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_box_collision`

**Collision rate coefficient from the discrete sum.** First take the side
length L to infinity at fixed t. Then take the long-time limit of this leading
term. The result is the distinguishable cross section times the relative speed.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_box_collision {m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (K : PhyslibColdAtoms.Scattering.Space3) :
  Filter.Tendsto
    (fun t =>
      Filter.atTop.limUnder fun L =>
        L ^ 3 *
          PhyslibColdAtoms.Scattering.RelativeStates.boxRate
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) K
            (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a) L t)
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
        PhyslibColdAtoms.Scattering.RelativeStates.speed
          (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) ‖K‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
