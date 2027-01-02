# A moving atom between two beams on distinct transitions

Module `PhyslibColdAtoms.Trap.VAtom`, source [`PhyslibColdAtoms/Trap/VAtom.lean`](../../../PhyslibColdAtoms/Trap/VAtom.lean).

## Overview

Consider one ground level and two excited levels. Opposing beams couple
the ground level to a different excited level each. The common decay
rate `Γ` sets the frequency unit, `d = Δ/Γ` is the laser detuning and
`u = kv/Γ` the signed Doppler shift. In the rotating frame the diagonal
energies are `0, -(d-u), -(d+u)` in units of `ħΓ`. Each coupling is
`g = Ω/(2Γ)`. The two decay channels are independent.

The stationary optical Bloch equations determine eight real coordinates.
Eliminating five leaves a three by three system for the total excited
population, the difference of the populations and the imaginary part
of the coherence between the excited states. Its determinant is a sum
of nonnegative terms with a strictly positive first term at all speeds.

## Key results

* `denominator_pos` proves the reduced system is nonsingular.
* `steady_solves` constructs the stationary coordinates.
* `steady_unique` identifies every solution, including the excited-state
  coherence.
* `populations` gives the sum and difference of the excited populations
  of every stationary solution.

## Hypotheses

Assume prescribed velocity, equal positive real couplings, independent
decay only to the common ground state, and the rotating-wave and
stationary approximations. The optical Bloch equations are specified
by `Stationary`. This is a two-beam, three-level model, separate from
the six-beam force model.

### `PhyslibColdAtoms.Doppler.VAtom.Coords`

Real coordinates of the Hermitian, trace-one matrix. The excited
populations are `p,q`. The upper off-diagonal entries in row order are
`x+i y`, `a+i b` and `e+i f`.

```lean
structure PhyslibColdAtoms.Doppler.VAtom.Coords : Type
```

Definition:

```lean
@[ext] structure Coords where
  p : ℝ
  q : ℝ
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  e : ℝ
  f : ℝ
```

### `PhyslibColdAtoms.Doppler.VAtom.Coords.ext`

Two coordinate records agree when all eight real entries agree.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.Coords.ext {x y : PhyslibColdAtoms.Doppler.VAtom.Coords}
  (p : x.p = y.p) (q : x.q = y.q) :
  x.x = y.x → x.y = y.y → ∀ (a : x.a = y.a) (b : x.b = y.b) (e : x.e = y.e) (f : x.f = y.f), x = y
```

Hypotheses:

- `p : x✝.p = y✝.p`
- `q : x✝.q = y✝.q`
- `x : x✝.x = y✝.x`
- `y : x✝.y = y✝.y`
- `a : x✝.a = y✝.a`
- `b : x✝.b = y✝.b`
- `e : x✝.e = y✝.e`
- `f : x✝.f = y✝.f`

### `PhyslibColdAtoms.Doppler.VAtom.Coords.ext_iff`

Equality of coordinate records is equivalent to equality of their eight entries.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.Coords.ext_iff {x y : PhyslibColdAtoms.Doppler.VAtom.Coords} :
  x = y ↔
    x.p = y.p ∧ x.q = y.q ∧ x.x = y.x ∧ x.y = y.y ∧ x.a = y.a ∧ x.b = y.b ∧ x.e = y.e ∧ x.f = y.f
```

### `PhyslibColdAtoms.Doppler.VAtom.RealParts`

Population equations and the real parts of the coherence equations.

```lean
structure PhyslibColdAtoms.Doppler.VAtom.RealParts (g d u : ℝ) (ρ : PhyslibColdAtoms.Doppler.VAtom.Coords) :
  Prop
```

Definition:

```lean
structure RealParts (g d u : ℝ) (ρ : Coords) : Prop where
  popP : ρ.p = 2 * g * ρ.y
  popQ : ρ.q = 2 * g * ρ.b
  geP : ρ.x = 2 * ((d - u) * ρ.y - g * ρ.f)
  geQ : ρ.a = 2 * ((d + u) * ρ.b + g * ρ.f)
  ee : ρ.e = g * (ρ.y + ρ.b) + 2 * u * ρ.f
```

### `PhyslibColdAtoms.Doppler.VAtom.Stationary`

All eight real optical Bloch equations at stationarity.

```lean
structure PhyslibColdAtoms.Doppler.VAtom.Stationary (g d u : ℝ) (ρ : PhyslibColdAtoms.Doppler.VAtom.Coords) :
  Prop
```

Definition:

```lean
structure Stationary (g d u : ℝ) (ρ : Coords) : Prop extends RealParts g d u ρ where
  imP : ρ.y = 2 * (g * (1 - 2 * ρ.p - ρ.q - ρ.e) - (d - u) * ρ.x)
  imQ : ρ.b = 2 * (g * (1 - ρ.p - 2 * ρ.q - ρ.e) - (d + u) * ρ.a)
  imE : ρ.f = g * (ρ.x - ρ.a) - 2 * u * ρ.e
```

### `PhyslibColdAtoms.Doppler.VAtom.denominator`

`r = 4g²` is half of one beam's saturation parameter.

```lean
def PhyslibColdAtoms.Doppler.VAtom.denominator (r d u : ℝ) : ℝ
```

Definition:

```lean
def denominator (r d u : ℝ) : ℝ :=
  (1 + 4 * u ^ 2) * (1 + 4 * (d - u) ^ 2) * (1 + 4 * (d + u) ^ 2) +
  2 * r * (1 + 4 * u ^ 2) * (12 * d ^ 2 + 4 * u ^ 2 + 3) +
  r ^ 2 * (4 * d ^ 2 + 20 * u ^ 2 + 9) + 4 * r ^ 3
```

### `PhyslibColdAtoms.Doppler.VAtom.denominator_pos`

The stationary denominator is positive even at coincident resonances.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.denominator_pos {r : ℝ} (hr : 0 ≤ r) (d u : ℝ) :
  0 < PhyslibColdAtoms.Doppler.VAtom.denominator r d u
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Doppler.VAtom.total`

Total stationary excited population.

```lean
def PhyslibColdAtoms.Doppler.VAtom.total (r d u : ℝ) : ℝ
```

Definition:

```lean
def total (r d u : ℝ) : ℝ :=
  2 * r * ((1 + r + 4 * u ^ 2) ^ 2 + 4 * d ^ 2 * (1 + 4 * u ^ 2)) / denominator r d u
```

### `PhyslibColdAtoms.Doppler.VAtom.imbalance`

Difference of the stationary excited populations, or dimensionless
radiation force measured in units of `ħkΓ`.

```lean
def PhyslibColdAtoms.Doppler.VAtom.imbalance (r d u : ℝ) : ℝ
```

Definition:

```lean
def imbalance (r d u : ℝ) : ℝ :=
  16 * d * r * u * (1 + 4 * u ^ 2) / denominator r d u
```

### `PhyslibColdAtoms.Doppler.VAtom.coherence`

Imaginary part of the stationary coherence between the excited levels.

```lean
def PhyslibColdAtoms.Doppler.VAtom.coherence (r d u : ℝ) : ℝ
```

Definition:

```lean
def coherence (r d u : ℝ) : ℝ :=
  -4 * r * u * (1 + r + 4 * u ^ 2) / denominator r d u
```

### `PhyslibColdAtoms.Doppler.VAtom.reducedMatrix`

Coefficients in the reduced stationary equations.

```lean
def PhyslibColdAtoms.Doppler.VAtom.reducedMatrix (r d u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ
```

Definition:

```lean
def reducedMatrix (r d u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + 4 * r + 4 * d ^ 2 + 4 * u ^ 2, -8 * d * u, 8 * r * u;
    -8 * d * u, 1 + r + 4 * d ^ 2 + 4 * u ^ 2, -4 * r * d;
    2 * u, -d, 1 + r + 4 * u ^ 2]
```

### `PhyslibColdAtoms.Doppler.VAtom.reduced_det`

The reduced stationary system has the displayed denominator as its determinant.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.reduced_det (r d u : ℝ) :
  (PhyslibColdAtoms.Doppler.VAtom.reducedMatrix r d u).det =
    PhyslibColdAtoms.Doppler.VAtom.denominator r d u
```

### `PhyslibColdAtoms.Doppler.VAtom.steady`

Solve for all stationary coordinates from the total and difference
of populations and the excited-state coherence.

```lean
def PhyslibColdAtoms.Doppler.VAtom.steady (g d u : ℝ) : PhyslibColdAtoms.Doppler.VAtom.Coords
```

Definition:

```lean
def steady (g d u : ℝ) : Coords :=
  let r := 4 * g ^ 2
  let p := (total r d u + imbalance r d u) / 2
  let q := (total r d u - imbalance r d u) / 2
  let f := coherence r d u
  let y := p / (2 * g)
  let b := q / (2 * g)
  ⟨p, q, 2 * ((d - u) * y - g * f), y, 2 * ((d + u) * b + g * f), b,
    g * (y + b) + 2 * u * f, f⟩
```

### `PhyslibColdAtoms.Doppler.VAtom.steady_solves`

The proposed coordinates solve all eight real equations.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.steady_solves {g : ℝ} (hg : 0 < g) (d u : ℝ) :
  PhyslibColdAtoms.Doppler.VAtom.Stationary g d u (PhyslibColdAtoms.Doppler.VAtom.steady g d u)
```

Hypotheses:

- `hg : 0 < g`

### `PhyslibColdAtoms.Doppler.VAtom.populations`

Any stationary solution has the same two count rates and coherence.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.populations {g d u : ℝ} (hg : 0 < g)
  {ρ : PhyslibColdAtoms.Doppler.VAtom.Coords}
  (h : PhyslibColdAtoms.Doppler.VAtom.Stationary g d u ρ) :
  ρ.p + ρ.q = PhyslibColdAtoms.Doppler.VAtom.total (4 * g ^ 2) d u ∧
    ρ.p - ρ.q = PhyslibColdAtoms.Doppler.VAtom.imbalance (4 * g ^ 2) d u ∧
      ρ.f = PhyslibColdAtoms.Doppler.VAtom.coherence (4 * g ^ 2) d u
```

Hypotheses:

- `hg : 0 < g`
- `h : PhyslibColdAtoms.Doppler.VAtom.Stationary g d u ρ`

### `PhyslibColdAtoms.Doppler.VAtom.steady_unique`

The steady state is unique in the trace-one Hermitian coordinates.

```lean
theorem PhyslibColdAtoms.Doppler.VAtom.steady_unique {g d u : ℝ} (hg : 0 < g)
  {ρ : PhyslibColdAtoms.Doppler.VAtom.Coords}
  (h : PhyslibColdAtoms.Doppler.VAtom.Stationary g d u ρ) :
  ρ = PhyslibColdAtoms.Doppler.VAtom.steady g d u
```

Hypotheses:

- `hg : 0 < g`
- `h : PhyslibColdAtoms.Doppler.VAtom.Stationary g d u ρ`
