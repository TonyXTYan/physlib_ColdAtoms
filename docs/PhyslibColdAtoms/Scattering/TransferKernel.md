# Variation of the collision probability with wave vector transfer

Module `PhyslibColdAtoms.Scattering.TransferKernel`, source [`PhyslibColdAtoms/Scattering/TransferKernel.lean`](../../../PhyslibColdAtoms/Scattering/TransferKernel.lean).

## Overview

A transfer Q changes the relative wave vector from K to K + Q. To compare
a sum over discrete transfers with an integral, we need to know how much
the leading probability can vary across one cell of the reciprocal lattice.

The square of the sinc function has Lipschitz constant one. This follows
by writing sinc as an average of cosines. On the ball of transfers of radius R
the outgoing wave number is at most ‖K‖ + R. Combining these two bounds gives
a Lipschitz constant proportional to t³ (‖K‖ + R) for the probability.

## Key results

* `probability_lipschitz` bounds the change between any two transfers in the ball.
* `probability_zero_norm` evaluates the term omitted from the sum at zero transfer.
* `integrable_probability_transfer` proves integrability over all transfers.

## Hypotheses

The kernel is the squared first-order amplitude for a distinguishable pair
with constant real contact matrix element g. The slope bound assumes positive
reduced mass, observation time and radius. It includes the elastic energy shell.
The value at zero transfer describes the kernel alone. The survival probability
would also involve the incident amplitude.

### `PhyslibColdAtoms.Scattering.RelativeStates.kernelSlope`

A Lipschitz constant for the leading probability on the transfer ball of
radius R. It grows cubically with observation time and linearly with R.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.kernelSlope (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t R : ℝ) : ℝ
```

Definition:

```lean
def kernelSlope (μ : ℝ) (K : Space3) (g t R : ℝ) : ℝ :=
  g ^ 2 * t ^ 3 * (‖K‖ + R) / (2 * μ * ℏ)
```

### `PhyslibColdAtoms.Scattering.RelativeStates.kernelSlope_nonneg`

The slope bound is nonnegative for either sign of the contact matrix element.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.kernelSlope_nonneg {μ t R : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g : ℝ) (ht : 0 < t) (hR : 0 < R) :
  0 ≤ PhyslibColdAtoms.Scattering.RelativeStates.kernelSlope μ K g t R
```

Hypotheses:

- `hμ : 0 < μ`
- `ht : 0 < t`
- `hR : 0 < R`

### `PhyslibColdAtoms.Scattering.RelativeStates.probability_lipschitz`

**Variation over a bounded set of transfers.** For positive mass, time
and radius this controls the difference between the leading probabilities at
any two points of the closed ball, even at a vanishing energy gap.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.probability_lipschitz {μ t R : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g : ℝ) (ht : 0 < t) (hR : 0 < R)
  (x y : PhyslibColdAtoms.Scattering.Space3) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
  ‖PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t x -
        PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t y‖ ≤
    PhyslibColdAtoms.Scattering.RelativeStates.kernelSlope μ K g t R * ‖x - y‖
```

Hypotheses:

- `hμ : 0 < μ`
- `ht : 0 < t`
- `hR : 0 < R`
- `hx : ‖x‖ ≤ R`
- `hy : ‖y‖ ≤ R`

### `PhyslibColdAtoms.Scattering.RelativeStates.probability_zero_norm`

The forward channel has zero energy gap. Its value gives the contribution
at the origin before that channel is omitted from a transfer sum.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.probability_zero_norm (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t : ℝ) :
  ‖PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t 0‖ =
    g ^ 2 * (t / ↑Constants.ℏ) ^ 2
```

### `PhyslibColdAtoms.Scattering.RelativeStates.integrable_probability_transfer`

At every finite time the leading probability is integrable over all
three-dimensional transfers by translation from the outgoing wave vector.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.integrable_probability_transfer {μ : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t : ℝ) :
  MeasureTheory.Integrable (PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t)
    MeasureTheory.volume
```

Hypotheses:

- `hμ : 0 < μ`
