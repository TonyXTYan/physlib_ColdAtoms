# Friction from two optical Bloch transitions and from a rate model

Module `PhyslibColdAtoms.Trap.VForce`, source [`PhyslibColdAtoms/Trap/VForce.lean`](../../../PhyslibColdAtoms/Trap/VForce.lean).

## Overview

Use the two-beam geometry of `VAtom`, where the two beams have opposite
circular polarisations and each drives a distinct excited state.
In units of `ħkΓ` the stationary force is the population difference
`imbalance`. The rate model instead lets each beam saturate the other
with a weight falling with their frequency difference. Both predict
the same counting rates at rest. Their friction coefficients can
nevertheless differ to first order in velocity.

## Key results

* `at_rest` gives the exact zero-speed rate in each beam.
* `interpolated_eq` compares the signed forces at any velocity, including zero.
* `imbalance_deriv` and `interpolated_deriv` give both slopes.
* `slope_bias` gives the fractional discrepancy of their slopes.
* `underestimate_iff` identifies the crossover at saturation four per beam.

## Hypotheses

Here `r = s/2 = 4g²`, where `s` is the saturation of each of **two**
beams. The linewidth sets the frequency unit. Use stationary optical
Bloch dynamics for a three-level atom, independent decay to the ground
state and no mean emission recoil. The comparison concerns this line
geometry. Additional transverse beams or levels change the equations.

### `PhyslibColdAtoms.Doppler.VAtom.overlap`

Two equally bright beams separated by `2u` linewidths.

```lean
def PhyslibColdAtoms.Doppler.VAtom.overlap (r u : ℝ) : ℝ
```

Definition:

```lean
def overlap (r u : ℝ) : ℝ := 2 * r + 2 * r / (1 + 16 * u ^ 2 / (1 + 2 * r))
```

### `PhyslibColdAtoms.Doppler.VAtom.overlap_nonneg`

Two beams with nonnegative saturation have nonnegative effective overlap.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.overlap_nonneg {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
  0 ≤ PhyslibColdAtoms.Doppler.VAtom.overlap r u
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.interpolated`

Interpolated radiation force in units of `ħkΓ`.

```lean
def PhyslibColdAtoms.Doppler.VAtom.interpolated (r d u : ℝ) : ℝ
```

Definition:

```lean
def interpolated (r d u : ℝ) : ℝ := excess d (2 * r) u (overlap r u)
```

### `PhyslibColdAtoms.Doppler.VAtom.multiplier`

Multiplier taking the stationary Bloch force to that of the common
saturation model. It is defined even where the force vanishes.

```lean
def PhyslibColdAtoms.Doppler.VAtom.multiplier (r d u : ℝ) : ℝ
```

Definition:

```lean
def multiplier (r d u : ℝ) : ℝ :=
  denominator r d u / ((1 + 4 * u ^ 2) * pair d u (overlap r u))
```

### `PhyslibColdAtoms.Doppler.VAtom.interpolated_eq`

Ratio of the two signed forces off the zeros, extended through them.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.interpolated_eq {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
  PhyslibColdAtoms.Doppler.VAtom.interpolated r d u =
    PhyslibColdAtoms.Doppler.VAtom.multiplier r d u * PhyslibColdAtoms.Doppler.VAtom.imbalance r d u
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.denominator_zero`

At zero velocity the denominator factors into the line denominator
and a coherence term.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.denominator_zero (r d : ℝ) :
  PhyslibColdAtoms.Doppler.VAtom.denominator r d 0 =
    (1 + 4 * r + 4 * d ^ 2) * ((1 + r) ^ 2 + 4 * d ^ 2)
```

### `PhyslibColdAtoms.Doppler.VAtom.at_rest`

At rest each axial rate in units of `Γ` is exactly that of the
common-saturation rule.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.at_rest {g d : ℝ} (hg : 0 < g)
  {ρ : PhyslibColdAtoms.Doppler.VAtom.Coords}
  (h : PhyslibColdAtoms.Doppler.VAtom.Stationary g d 0 ρ) :
  have r := 4 * g ^ 2;
  ρ.p = r / PhyslibColdAtoms.Doppler.line d 0 (PhyslibColdAtoms.Doppler.VAtom.overlap r 0) ∧
    ρ.q = r / PhyslibColdAtoms.Doppler.line d 0 (PhyslibColdAtoms.Doppler.VAtom.overlap r 0)
```

Hypotheses:

- `hg : 0 < g`
- `h : PhyslibColdAtoms.Doppler.VAtom.Stationary g d 0 ρ`

### `PhyslibColdAtoms.Doppler.VAtom.slope`

Slope of the dimensionless Bloch force at rest.

```lean
def PhyslibColdAtoms.Doppler.VAtom.slope (r d : ℝ) : ℝ
```

Definition:

```lean
def slope (r d : ℝ) : ℝ :=
  16 * d * r / ((1 + 4 * r + 4 * d ^ 2) * ((1 + r) ^ 2 + 4 * d ^ 2))
```

### `PhyslibColdAtoms.Doppler.VAtom.imbalance_deriv`

The derivative of the population difference gives the force slope at rest.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.imbalance_deriv {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Doppler.VAtom.imbalance r d)
    (PhyslibColdAtoms.Doppler.VAtom.slope r d) 0
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.multiplier_cont`

The force multiplier is continuous in velocity, including at zero force.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.multiplier_cont {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
  ContinuousAt (PhyslibColdAtoms.Doppler.VAtom.multiplier r d) u
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.slope_bias`

The rate model's friction multiplier at zero velocity.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.slope_bias {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
  PhyslibColdAtoms.Doppler.VAtom.multiplier r d 0 = 1 + r * (r - 2) / (1 + 4 * r + 4 * d ^ 2)
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.interpolated_deriv`

The rate force has this derivative for any detuning and intensity.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.interpolated_deriv {r : ℝ} (hr : 0 ≤ r) (d : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Doppler.VAtom.interpolated r d)
    (PhyslibColdAtoms.Doppler.VAtom.multiplier r d 0 * PhyslibColdAtoms.Doppler.VAtom.slope r d) 0
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.underestimate_iff`

At nonzero detuning and positive intensity, the rate model
underestimates the magnitude of friction precisely for `s < 4`.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.underestimate_iff {r d : ℝ} (hr : 0 < r) (hd : d ≠ 0) :
  |PhyslibColdAtoms.Doppler.VAtom.multiplier r d 0 * PhyslibColdAtoms.Doppler.VAtom.slope r d| <
      |PhyslibColdAtoms.Doppler.VAtom.slope r d| ↔
    2 * r < 4
```

Hypotheses:

- `hr : 0 < r`
- `hd : d ≠ 0`
