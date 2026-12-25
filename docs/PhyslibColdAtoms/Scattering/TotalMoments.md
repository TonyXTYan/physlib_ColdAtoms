# How far the total momentum of two Gaussian atoms spreads

Module `PhyslibColdAtoms.Scattering.TotalMoments`, source [`PhyslibColdAtoms/Scattering/TotalMoments.lean`](../../../PhyslibColdAtoms/Scattering/TotalMoments.lean).

## Overview

The Doppler shifts of two atoms depend on their total momentum `P` along the momentum `ħq` that the laser gives. Here are the
mean square and the mean fourth power of `q·(P - P₀)`, in the beam and in the scattered atoms.

## Key results

* `gaussian_moments` : the first four moments of `q·Q` with the weight `e^{-b|Q|²}`.
* `totalSpread` : the bound `X = 1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²` with `a = s₁²μ₁² + s₂²μ₂²`.
* `integral_moment_beam`, `integral_moment_scattered` : **the mean of `(q·(P - P₀))²` is at most `|q|²X` and that of the fourth power
  at most `3|q|⁴X²`**, for the atoms of the beam in one direction and for the scattered atoms.

## A. Moments of a Gaussian

### `PhyslibColdAtoms.Scattering.integrable_pow_mul_exp`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_pow_mul_exp {b : ℝ} (hb : 0 < b)
  (q : PhyslibColdAtoms.Scattering.Space3) (n : ℕ) :
  MeasureTheory.Integrable (fun Q => inner ℝ q Q ^ n * Real.exp (-(b * ‖Q‖ ^ 2)))
    MeasureTheory.volume
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.moment_step`

Each moment from the one two below.

```lean
theorem PhyslibColdAtoms.Scattering.moment_step {b : ℝ} (hb : 0 < b)
  (q : PhyslibColdAtoms.Scattering.Space3) (n : ℕ) :
  2 * b *
      ∫ (Q : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q Q ^ (n + 1) * Real.exp (-(b * ‖Q‖ ^ 2)) =
    ↑n * ‖q‖ ^ 2 *
      ∫ (Q : PhyslibColdAtoms.Scattering.Space3), inner ℝ q Q ^ (n - 1) * Real.exp (-(b * ‖Q‖ ^ 2))
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.gaussian_moments`

**The first four moments**, with the number `N` of all and the mean square `σ² = |q|²/2b`.

```lean
theorem PhyslibColdAtoms.Scattering.gaussian_moments {b : ℝ} (hb : 0 < b)
  (q : PhyslibColdAtoms.Scattering.Space3) :
  ∃ N σ,
    N = ∫ (Q : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(b * ‖Q‖ ^ 2)) ∧
      σ = ‖q‖ ^ 2 / (2 * b) ∧
        ∫ (Q : PhyslibColdAtoms.Scattering.Space3), inner ℝ q Q ^ 1 * Real.exp (-(b * ‖Q‖ ^ 2)) =
            0 ∧
          ∫ (Q : PhyslibColdAtoms.Scattering.Space3), inner ℝ q Q ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) =
              σ * N ∧
            ∫ (Q : PhyslibColdAtoms.Scattering.Space3),
                  inner ℝ q Q ^ 3 * Real.exp (-(b * ‖Q‖ ^ 2)) =
                0 ∧
              ∫ (Q : PhyslibColdAtoms.Scattering.Space3),
                  inner ℝ q Q ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) =
                3 * σ ^ 2 * N
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.shifted_moments`

The moments about another centre.

```lean
theorem PhyslibColdAtoms.Scattering.shifted_moments {b : ℝ} (hb : 0 < b)
  (q : PhyslibColdAtoms.Scattering.Space3) (h : ℝ) :
  ∫ (Q : PhyslibColdAtoms.Scattering.Space3), (inner ℝ q Q + h) ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) ≤
      (‖q‖ ^ 2 / (2 * b) + h ^ 2) *
        ∫ (Q : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(b * ‖Q‖ ^ 2)) ∧
    ∫ (Q : PhyslibColdAtoms.Scattering.Space3), (inner ℝ q Q + h) ^ 4 * Real.exp (-(b * ‖Q‖ ^ 2)) ≤
      3 * (‖q‖ ^ 2 / (2 * b) + h ^ 2) ^ 2 *
        ∫ (Q : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(b * ‖Q‖ ^ 2))
```

Hypotheses:

- `hb : 0 < b`

## B. Two Gaussian atoms

### `PhyslibColdAtoms.Scattering.totalSpread`

The spread of the total momentum, along any direction, of the pairs with the relative wave number `k`: the width
`1/(4a)` with `a = s₁²μ₁² + s₂²μ₂²`, and how far the centre moves with the direction of the relative momentum.

```lean
def PhyslibColdAtoms.Scattering.totalSpread (s₁ s₂ μ₁ μ₂ k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def totalSpread (s₁ s₂ μ₁ μ₂ k : ℝ) : ℝ :=
  1 / (4 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2)) + 4 * k ^ 2 * (s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) ^ 2 / (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) ^ 2
```

### `PhyslibColdAtoms.Scattering.totalSpread_pos`

```lean
theorem PhyslibColdAtoms.Scattering.totalSpread_pos {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (k : ℝ) : 0 < PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integrable_pow_mul_sq`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_pow_mul_sq {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (q₁ q₂ q : PhyslibColdAtoms.Scattering.Space3) (n : ℕ) :
  MeasureTheory.Integrable
    (fun P =>
      inner ℝ q (P - (q₁ + q₂)) ^ n *
        Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`

### `PhyslibColdAtoms.Scattering.integral_moment_mul`

Two relative momenta in the directions `e`, `e'`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_moment_mul {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  (q : PhyslibColdAtoms.Scattering.Space3) (e e' : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q (P - (q₁ + q₂)) ^ 2 *
          (PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) *
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')) ≤
      ‖q‖ ^ 2 * PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) *
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e') ∧
    ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q (P - (q₁ + q₂)) ^ 4 *
          (PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) *
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')) ≤
      3 * (‖q‖ ^ 2 * PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) *
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`

### `PhyslibColdAtoms.Scattering.integral_moment_beam`

**The beam's atoms in one direction.**

```lean
theorem PhyslibColdAtoms.Scattering.integral_moment_beam {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  (q : PhyslibColdAtoms.Scattering.Space3) (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q (P - (q₁ + q₂)) ^ 2 *
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑n) ^ 2 ≤
      ‖q‖ ^ 2 * PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑n) ^ 2 ∧
    ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q (P - (q₁ + q₂)) ^ 4 *
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑n) ^ 2 ≤
      3 * (‖q‖ ^ 2 * PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑n) ^ 2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`

### `PhyslibColdAtoms.Scattering.integral_scattered_le`

A bound for every pair of directions is one for the scattered atoms, which come from all directions of the beam.

```lean
theorem PhyslibColdAtoms.Scattering.integral_scattered_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ}
  {w : PhyslibColdAtoms.Scattering.Space3 → ℝ} (cw : Continuous w) {X : ℝ}
  (iw :
    MeasureTheory.Integrable
      (fun P => w P * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2)
      MeasureTheory.volume)
  (h :
    ∀ (e e' : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          w P *
            (PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) *
              PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')) ≤
        X *
          ∫ (P : PhyslibColdAtoms.Scattering.Space3),
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) *
              PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      w P *
        (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
              (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
          2 ≤
    X *
      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
              (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
          2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `cw : Continuous w`
- `iw : MeasureTheory.Integrable (fun P => w P * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2) MeasureTheory.volume`
- `h : ∀ (e e' : ↑PhyslibColdAtoms.Scattering.Direction), ∫ (P : PhyslibColdAtoms.Scattering.Space3), w P * (PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) * PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')) ≤ X * ∫ (P : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) * PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e')`

### `PhyslibColdAtoms.Scattering.integral_moment_scattered`

**The scattered atoms.**

```lean
theorem PhyslibColdAtoms.Scattering.integral_moment_scattered {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  (q : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q (P - (q₁ + q₂)) ^ 2 *
          (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
            2 ≤
      ‖q‖ ^ 2 * PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
            2 ∧
    ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        inner ℝ q (P - (q₁ + q₂)) ^ 4 *
          (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
            2 ≤
      3 * (‖q‖ ^ 2 * PhyslibColdAtoms.Scattering.totalSpread s₁ s₂ μ₁ μ₂ k) ^ 2 *
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
            2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
