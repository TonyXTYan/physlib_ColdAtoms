# Large momentum transfers in a contact collision

Module `PhyslibColdAtoms.Scattering.TransferTail`, source [`PhyslibColdAtoms/Scattering/TransferTail.lean`](../../../PhyslibColdAtoms/Scattering/TransferTail.lean).

## Overview

When the transfer Q is at least four times the incident relative wave number,
the energy change is at least half the kinetic energy associated with Q.
The leading probability then falls at least as fast as the inverse fourth
power of the transfer, uniformly in time. In three dimensions this gives an
integrated tail of order 1/R beyond wave number R.

## Key results

* `integral_inv_fourth_tail` evaluates the radial integral outside a sphere.
* `integral_tail_le` allows an integrand that also depends on direction.
* `kinetic_gap_lower` bounds the energy gap at large transfers.
* `probability_tail_le` gives the explicit bound for contact scattering.

## Hypotheses

The radius and the reduced mass are positive. The probability is the leading
perturbative term with constant matrix element g. The bound is independent
of the sign of g and the observation time.

### `PhyslibColdAtoms.BoxSum.integrable_inv_fourth_tail`

The inverse fourth power is absolutely integrable outside every sphere
of positive radius in three dimensions.

```lean
theorem PhyslibColdAtoms.BoxSum.integrable_inv_fourth_tail {R : ℝ} (hR : 0 < R) (C : ℝ) :
  MeasureTheory.IntegrableOn (fun x => C / ‖x‖ ^ 4) {x | R ≤ ‖x‖} MeasureTheory.volume
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibColdAtoms.BoxSum.integral_inv_fourth_tail`

**Integrated tail.** The volume element contributes a factor 4πr²,
leaving just the integral of C/r² from R to infinity.

```lean
theorem PhyslibColdAtoms.BoxSum.integral_inv_fourth_tail {R : ℝ} (hR : 0 < R) (C : ℝ) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | R ≤ ‖x‖}, C / ‖x‖ ^ 4 = 4 * Real.pi * C / R
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibColdAtoms.BoxSum.integral_tail_le`

An inverse fourth power bound outside a sphere suffices for the same
integrated estimate, even when F has angular dependence.

```lean
theorem PhyslibColdAtoms.BoxSum.integral_tail_le {R C : ℝ} {F : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hR : 0 < R) (hF : MeasureTheory.Integrable F MeasureTheory.volume)
  (hb : ∀ (x : PhyslibColdAtoms.Scattering.Space3), R ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in {x | R ≤ ‖x‖}, ‖F x‖ ≤ 4 * Real.pi * C / R
```

Hypotheses:

- `hR : 0 < R`
- `hF : MeasureTheory.Integrable F MeasureTheory.volume`
- `hb : ∀ (x : PhyslibColdAtoms.Scattering.Space3), R ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4`

### `PhyslibColdAtoms.Scattering.RelativeStates.tailConstant`

Coefficient of the inverse fourth power bound for the contact probability.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.tailConstant (μ g : ℝ) : ℝ
```

Definition:

```lean
noncomputable def tailConstant (μ g : ℝ) : ℝ := 64 * μ ^ 2 * g ^ 2 / ℏ ^ 4
```

### `PhyslibColdAtoms.Scattering.RelativeStates.tailConstant_nonneg`

The coefficient is nonnegative for either sign of the interaction.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tailConstant_nonneg (μ g : ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.RelativeStates.tailConstant μ g
```

### `PhyslibColdAtoms.Scattering.RelativeStates.kinetic_gap_lower`

At transfers of length at least four times the incident wave
number the change in energy is at least half the kinetic energy of
the transfer. This also holds for zero incident momentum.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.kinetic_gap_lower {μ : ℝ}
  {K Q : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (hK : 4 * ‖K‖ ≤ ‖Q‖) :
  ↑Constants.ℏ ^ 2 * ‖Q‖ ^ 2 / (4 * μ) ≤
    PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K + Q‖ - PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖
```

Hypotheses:

- `hμ : 0 < μ`
- `hK : 4 * ‖K‖ ≤ ‖Q‖`

### `PhyslibColdAtoms.Scattering.RelativeStates.probability_tail_le`

**Uniform bound at large transfer.** Once the transferred wave number
is at least four times the incident relative wave number, the leading
probability is at most 64μ²g²/(ℏ⁴‖Q‖⁴) at any observation time.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.probability_tail_le {μ : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (g t : ℝ)
  {Q : PhyslibColdAtoms.Scattering.Space3} (hK : 4 * ‖K‖ ≤ ‖Q‖) (hQ : 0 < ‖Q‖) :
  ‖PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t Q‖ ≤
    PhyslibColdAtoms.Scattering.RelativeStates.tailConstant μ g / ‖Q‖ ^ 4
```

Hypotheses:

- `hμ : 0 < μ`
- `hK : 4 * ‖K‖ ≤ ‖Q‖`
- `hQ : 0 < ‖Q‖`
