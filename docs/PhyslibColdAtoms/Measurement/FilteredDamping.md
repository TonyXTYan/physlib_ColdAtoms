# The energy of a mode under feedback with finite bandwidth

Module `PhyslibColdAtoms.Measurement.FilteredDamping`, source [`PhyslibColdAtoms/Measurement/FilteredDamping.lean`](../../../PhyslibColdAtoms/Measurement/FilteredDamping.lean).

## Overview

Watch a density mode of angular frequency `ω`, in units of oscillator mass one.
A filter of bandwidth `B` smooths its measured displacement. The force opposes the
rate of change of the filter output `z`. With gain `γ` and two-sided white measurement
noise of intensity `S`, the model is

* `dx = v dt`,
* `dz = B(x − z)dt + B√S dW`,
* `dv = −ω²x dt − γ dz`.

The same noise enters the velocity and the filter output with opposite signs. In the
stationary equation for their product this gives the term `−γB²S`. Widening the filter
lets more noise into the velocity, even where the displacement variance stays fixed.

## Key results

* `stationary_iff` gives the unique solution of the six second-moment equations.
* `covariance_nonneg` checks that every linear combination has non-negative mean square.
* `energy_factor` gives the total energy in units of twice the potential energy.

## What is assumed

The stationary Lyapunov equations are the starting point. This does not construct a
stochastic process or prove convergence to stationarity. There is no delay, random
force from a bath or quantum back-action.

### `PhyslibColdAtoms.FilteredDamping.Moments`

The six distinct entries of the second moment matrix in the order `x, v, z`.

```lean
structure PhyslibColdAtoms.FilteredDamping.Moments : Type
```

Definition:

```lean
structure Moments where
  xx : ℝ
  xv : ℝ
  xz : ℝ
  vv : ℝ
  vz : ℝ
  zz : ℝ
```

### `PhyslibColdAtoms.FilteredDamping.Stationary`

The components of `A C + C Aᵀ + S b bᵀ = 0`, where the drift is
`(v, −ω²x − γB(x − z), B(x − z))` and `b = (0, −γB, B)`.

```lean
structure PhyslibColdAtoms.FilteredDamping.Stationary (ω γ B S : ℝ)
  (m : PhyslibColdAtoms.FilteredDamping.Moments) : Prop
```

Definition:

```lean
structure Stationary (ω γ B S : ℝ) (m : Moments) : Prop where
  xx : 2 * m.xv = 0
  xv : m.vv - ω ^ 2 * m.xx - γ * B * (m.xx - m.xz) = 0
  xz : m.vz + B * (m.xx - m.xz) = 0
  vv : -2 * ω ^ 2 * m.xv - 2 * γ * B * (m.xv - m.vz) + γ ^ 2 * B ^ 2 * S = 0
  vz : -ω ^ 2 * m.xz - γ * B * (m.xz - m.zz) + B * (m.xv - m.vz) - γ * B ^ 2 * S = 0
  zz : 2 * B * (m.xz - m.zz) + B ^ 2 * S = 0
```

### `PhyslibColdAtoms.FilteredDamping.steady`

The filter adds `γB⟨x²⟩` to the velocity variance above equal energy sharing.

```lean
def PhyslibColdAtoms.FilteredDamping.steady (ω γ B S : ℝ) : PhyslibColdAtoms.FilteredDamping.Moments
```

Definition:

```lean
noncomputable def steady (ω γ B S : ℝ) : Moments :=
  ⟨γ * S / 2, 0, 0, (ω ^ 2 + γ * B) * (γ * S / 2), -γ * B * S / 2, B * S / 2⟩
```

### `PhyslibColdAtoms.FilteredDamping.steady_stationary`

The moment equations have a solution even at zero measurement noise.

```lean
theorem PhyslibColdAtoms.FilteredDamping.steady_stationary (ω γ B S : ℝ) :
  PhyslibColdAtoms.FilteredDamping.Stationary ω γ B S
    (PhyslibColdAtoms.FilteredDamping.steady ω γ B S)
```

### `PhyslibColdAtoms.FilteredDamping.stationary_iff`

Positive angular frequency, gain and bandwidth determine every second moment.

```lean
theorem PhyslibColdAtoms.FilteredDamping.stationary_iff {ω γ B S : ℝ}
  {m : PhyslibColdAtoms.FilteredDamping.Moments} (hω : 0 < ω) (hγ : 0 < γ) (hB : 0 < B) :
  PhyslibColdAtoms.FilteredDamping.Stationary ω γ B S m ↔
    m = PhyslibColdAtoms.FilteredDamping.steady ω γ B S
```

Hypotheses:

- `hω : 0 < ω`
- `hγ : 0 < γ`
- `hB : 0 < B`

### `PhyslibColdAtoms.FilteredDamping.covariance_nonneg`

Every linear combination `a x + b v + c z` has non-negative mean square.
The cross term completes a square in `c − γ b`.

```lean
theorem PhyslibColdAtoms.FilteredDamping.covariance_nonneg {γ B S : ℝ} (ω : ℝ) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
  (hS : 0 ≤ S) (a b c : ℝ) :
  have q := PhyslibColdAtoms.FilteredDamping.steady ω γ B S;
  0 ≤ a ^ 2 * q.xx + b ^ 2 * q.vv + c ^ 2 * q.zz + 2 * (a * b * q.xv + a * c * q.xz + b * c * q.vz)
```

Hypotheses:

- `hγ : 0 ≤ γ`
- `hB : 0 ≤ B`
- `hS : 0 ≤ S`

### `PhyslibColdAtoms.FilteredDamping.energy_factor`

For a noisy detector the actual energy exceeds twice the potential energy
by a factor `1 + γB/(2ω²)`.

```lean
theorem PhyslibColdAtoms.FilteredDamping.energy_factor {ω γ B S : ℝ}
  {m : PhyslibColdAtoms.FilteredDamping.Moments} (hω : 0 < ω) (hγ : 0 < γ) (hB : 0 < B) (hS : 0 < S)
  (s : PhyslibColdAtoms.FilteredDamping.Stationary ω γ B S m) :
  (m.vv + ω ^ 2 * m.xx) / 2 / (ω ^ 2 * m.xx) = 1 + γ * B / (2 * ω ^ 2)
```

Hypotheses:

- `hω : 0 < ω`
- `hγ : 0 < γ`
- `hB : 0 < B`
- `hS : 0 < S`
- `s : PhyslibColdAtoms.FilteredDamping.Stationary ω γ B S m`
