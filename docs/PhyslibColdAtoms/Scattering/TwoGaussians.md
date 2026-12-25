# The wave of two Gaussian atoms in the total and the relative momentum

Module `PhyslibColdAtoms.Scattering.TwoGaussians`, source [`PhyslibColdAtoms/Scattering/TwoGaussians.lean`](../../../PhyslibColdAtoms/Scattering/TwoGaussians.lean).

## Overview

Two atoms with the Gaussian amplitudes `e^{-s₁²|p₁ - q₁|²}` and `e^{-s₂²|p₂ - q₂|²}` are independent of each other. Their total momentum
`P = p₁ + p₂` and relative momentum `K = μ₂p₁ - μ₁p₂`, with `μᵢ = mᵢ/(m₁ + m₂)`, are not, unless `s₁²m₁ = s₂²m₂`. This holds for
the ground states of two traps with the same frequency.

## Key results

* `pairExponent_relative` : for each `P` the relative wave is a Gaussian with `s² = s₁² + s₂²` whose centre moves with `P`.
* `pairExponent_add` : completing the square in `P`.
* `relativeWidthSq`, `relativeWidthSq_le`, `relativeWidthSq_eq_iff` : **all `P` together, the relative momentum has the width
  `1/σ² = μ₂²/s₁² + μ₁²/s₂²`**, with `σ² ≤ s₁² + s₂²`, and the two are equal exactly when `s₁²μ₁ = s₂²μ₂`.
* `isPairWave_twoAtoms` : two Gaussian atoms are a pair wave.

## Hypotheses

Both Gaussians are centred on the collision in space, at the time zero of the free flight. `MissedCollision` allows any two places.

## A. The exponents

### `PhyslibColdAtoms.Scattering.pairExponent`

The exponent of two Gaussian atoms, in the total momentum `Q` and the relative momentum `D`, both from their means.

```lean
def PhyslibColdAtoms.Scattering.pairExponent (s₁ s₂ μ₁ μ₂ : ℝ)
  (Q D : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def pairExponent (s₁ s₂ μ₁ μ₂ : ℝ) (Q D : Space3) : ℝ :=
  s₁ ^ 2 * ‖μ₁ • Q + D‖ ^ 2 + s₂ ^ 2 * ‖μ₂ • Q - D‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.relativeWidthSq`

The square of the width of the relative momentum: `1/σ² = μ₂²/s₁² + μ₁²/s₂²`.

```lean
def PhyslibColdAtoms.Scattering.relativeWidthSq (s₁ s₂ μ₁ μ₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def relativeWidthSq (s₁ s₂ μ₁ μ₂ : ℝ) : ℝ := s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2)
```

### `PhyslibColdAtoms.Scattering.pairExponent_eq`

```lean
theorem PhyslibColdAtoms.Scattering.pairExponent_eq (s₁ s₂ μ₁ μ₂ : ℝ)
  (Q D : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D =
    (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖Q‖ ^ 2 + 2 * (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) * inner ℝ Q D +
      (s₁ ^ 2 + s₂ ^ 2) * ‖D‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.totalWidth_pos`

```lean
theorem PhyslibColdAtoms.Scattering.totalWidth_pos {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) : 0 < s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.pairExponent_relative`

With the slope of the total momentum taken off, the exponent is a square in the relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.pairExponent_relative {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (Q D : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D =
    s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖Q‖ ^ 2 +
      (s₁ ^ 2 + s₂ ^ 2) * ‖D - ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • Q‖ ^ 2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.pairExponent_add`

The exponents of two relative momenta together, as a square in the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.pairExponent_add {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (Q D D' : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D +
      PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ Q D' =
    2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) *
        ‖Q + ((s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) / (2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2))) • (D + D')‖ ^
          2 +
      (PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖D + D'‖ ^ 2 / 2 +
        (s₁ ^ 2 + s₂ ^ 2) * ‖D - D'‖ ^ 2 / 2)
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.relativeWidthSq_eq`

The correlation can only widen the spread of the relative momentum: `σ² ≤ s₁² + s₂²`, and the difference is the square of
`s₁²μ₁ - s₂²μ₂`.

```lean
theorem PhyslibColdAtoms.Scattering.relativeWidthSq_eq {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) :
  PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ =
    s₁ ^ 2 + s₂ ^ 2 - (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2)
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.relativeWidthSq_le`

```lean
theorem PhyslibColdAtoms.Scattering.relativeWidthSq_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) : PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ ≤ s₁ ^ 2 + s₂ ^ 2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.relativeWidthSq_eq_iff`

They are the same exactly when `s₁²μ₁ = s₂²μ₂`: then total and relative momentum are independent.

```lean
theorem PhyslibColdAtoms.Scattering.relativeWidthSq_eq_iff {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) :
  PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ = s₁ ^ 2 + s₂ ^ 2 ↔
    s₁ ^ 2 * μ₁ = s₂ ^ 2 * μ₂
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.relativeWidthSq_pos`

```lean
theorem PhyslibColdAtoms.Scattering.relativeWidthSq_pos {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) : 0 < PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

## B. The wave of two Gaussian atoms

### `PhyslibColdAtoms.Scattering.twoAtoms`

**Two Gaussian atoms** with the mean momenta `q₁`, `q₂` and the widths `1/s₁`, `1/s₂`, for the total momentum `P` and the
relative momentum `K`: `p₁ = μ₁P + K` and `p₂ = μ₂P - K` with the fractions `μᵢ = mᵢ/(m₁ + m₂)` of the mass.

```lean
def PhyslibColdAtoms.Scattering.twoAtoms (s₁ s₂ μ₁ μ₂ : ℝ)
  (q₁ q₂ P K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def twoAtoms (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ P K : Space3) : ℂ :=
  gaussianPacket s₁ q₁ 0 (μ₁ • P + K) * gaussianPacket s₂ q₂ 0 (μ₂ • P - K)
```

### `PhyslibColdAtoms.Scattering.gaussianPacket_zero`

A Gaussian centred at the origin of space.

```lean
theorem PhyslibColdAtoms.Scattering.gaussianPacket_zero (s : ℝ) (q K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.gaussianPacket s q 0 K = ↑(Real.exp (-(s ^ 2 * ‖K - q‖ ^ 2)))
```

### `PhyslibColdAtoms.Scattering.integrable_exp_sq`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_exp_sq {a : ℝ} (ha : 0 < a)
  (q : PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.Integrable (fun K => Real.exp (-(a * ‖K - q‖ ^ 2))) MeasureTheory.volume
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibColdAtoms.Scattering.continuous_toLp_of_gaussian`

A family of waves below Gaussians whose centres move continuously is continuous in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_toLp_of_gaussian {S : ℝ} (hS0 : 0 < S)
  {m : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3} (cm : Continuous m)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (cφ : Continuous fun y => φ y.1 y.2)
  (sqb :
    ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ^ 2 ≤ Real.exp (-(2 * S * ‖K - m P‖ ^ 2)))
  (mL :
    ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (φ P) 2 MeasureTheory.volume) :
  Continuous fun P => MeasureTheory.MemLp.toLp (φ P) ⋯
```

Hypotheses:

- `hS0 : 0 < S`
- `cm : Continuous m`
- `cφ : Continuous fun y => φ y.1 y.2`
- `sqb : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ^ 2 ≤ Real.exp (-(2 * S * ‖K - m P‖ ^ 2))`
- `mL : ∀ (P : PhyslibColdAtoms.Scattering.Space3), MeasureTheory.MemLp (φ P) 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.twoAtoms_eq`

```lean
theorem PhyslibColdAtoms.Scattering.twoAtoms_eq {s₁ s₂ μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ = 1)
  (q₁ q₂ P K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K =
    ↑(Real.exp
        (-PhyslibColdAtoms.Scattering.pairExponent s₁ s₂ μ₁ μ₂ (P - (q₁ + q₂))
            (K - (μ₂ • q₁ - μ₁ • q₂))))
```

Hypotheses:

- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.norm_twoAtoms_le`

The bound for each total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.norm_twoAtoms_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ P K : PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖ ≤
    Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) *
      Real.exp
        (-((s₁ ^ 2 + s₂ ^ 2) *
            ‖K - (μ₂ • q₁ - μ₁ • q₂) -
                  ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂))‖ ^
              2))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.isPairWave_of_le`

A continuous wave below two Gaussian atoms is a pair wave, whatever its phase.

```lean
theorem PhyslibColdAtoms.Scattering.isPairWave_of_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3)
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (cφ : Continuous fun y => φ y.1 y.2)
  (hφ :
    ∀ (P K : PhyslibColdAtoms.Scattering.Space3),
      ‖φ P K‖ ≤ ‖PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖) :
  PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume φ
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `cφ : Continuous fun y => φ y.1 y.2`
- `hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ ‖PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖`

### `PhyslibColdAtoms.Scattering.isPairWave_twoAtoms`

**Two Gaussian atoms are a pair wave** in the sense of `IsPairWave`.

```lean
theorem PhyslibColdAtoms.Scattering.isPairWave_twoAtoms {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume
    (PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂)
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
