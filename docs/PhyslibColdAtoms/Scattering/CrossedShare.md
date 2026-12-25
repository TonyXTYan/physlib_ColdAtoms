# How many crossed pairs two Gaussian atoms make

Module `PhyslibColdAtoms.Scattering.CrossedShare`, source [`PhyslibColdAtoms/Scattering/CrossedShare.lean`](../../../PhyslibColdAtoms/Scattering/CrossedShare.lean).

## Overview

The atoms of two Gaussian packets have a relative momentum close to the sphere `|K| = k`, and the collision keeps `|K|`. A crossed pair
lies inside this sphere, so its amplitude falls off like a Gaussian in the distance `k - |K|`. The scattered atoms with a total momentum in
a window around the mean are nearly all of them once the window is wide against the spread.

## Key results

* `integral_scattered_sphere_le` : the scattered atoms on any sphere, summed over the total momentum.
* `integral_out_le` : **the number of atoms at any relative momentum `K` after the collision**,
  `≤ N (e^{-σ²|K - kn₀|²} + A e^{-σ²(k - |K|)²}/(2σ²k))²` for `|f| ≤ A`.
* `integral_window_ge` : **the scattered atoms in the window** `|P - P₀| < w`.

## Hypotheses

Those of `TwoGaussians`.

### `PhyslibColdAtoms.Scattering.continuous_sphereSum`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_sphereSum {s₁ s₂ μ₁ μ₂ : ℝ}
  (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) (r : ℝ) :
  Continuous fun P =>
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
        (r • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.integrable_env`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_env {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.Integrable
    (fun P => Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`

### `PhyslibColdAtoms.Scattering.sphereSum_le`

```lean
theorem PhyslibColdAtoms.Scattering.sphereSum_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) (r : ℝ)
  (P : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
        (r • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    4 * Real.pi * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integrable_sphereSum_sq`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_sphereSum_sq {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) (r : ℝ) :
  MeasureTheory.Integrable
    (fun P =>
      (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
            (r • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
        2)
    MeasureTheory.volume
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integrable_pairAmp_sq`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_pairAmp_sq {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ K : PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.Integrable (fun P => PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integral_pairAmp_sq`

```lean
theorem PhyslibColdAtoms.Scattering.integral_pairAmp_sq {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ K : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ^ 2 =
    PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
      Real.exp
          (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
              ‖K - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ^
        2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integral_scattered_sphere_le`

**The scattered atoms on a sphere of any radius `r`, summed over the total momentum**: at most those of a beam with the width `σ`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_scattered_sphere_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁)
  (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) (r : ℝ) :
  ∫ (P : PhyslibColdAtoms.Scattering.Space3),
      (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
            (r • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
        2 ≤
    PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
      (∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          Real.exp
            (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
                ‖r • ↑e - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle) ^
        2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.sphere_exp_eq`

The beam on a sphere of another radius: the distance of the two spheres costs a Gaussian factor.

```lean
theorem PhyslibColdAtoms.Scattering.sphere_exp_eq {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) {r : ℝ}
  (hr : 0 < r) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      Real.exp
        (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
            ‖r • ↑e - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle =
    Real.exp (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - r) ^ 2)) *
      (Real.pi *
          (1 -
            Real.exp (-(4 * (PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * (k * r))))) /
        (PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * (k * r)))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.sphere_exp_le`

```lean
theorem PhyslibColdAtoms.Scattering.sphere_exp_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) {r : ℝ}
  (hr : 0 < r) :
  r *
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        Real.exp
          (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ *
              ‖r • ↑e - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    Real.pi / (PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k) *
      Real.exp (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - r) ^ 2))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.integral_out_le`

**The number of atoms at any relative momentum `K` after the collision**, summed over the total momentum, where the scattering
amplitude is at most `A`. Only the size of the wave counts, so the atoms may start anywhere.

```lean
theorem PhyslibColdAtoms.Scattering.integral_out_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (e2 :
    ∀ (P K : PhyslibColdAtoms.Scattering.Space3),
      ‖φ P K‖ = PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K)
  {K : PhyslibColdAtoms.Scattering.Space3} {A : ℝ} (hA0 : 0 ≤ A)
  (hA : K ≠ 0 → ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude ‖K‖ (↑e) n‖ ≤ A)
  (co : Continuous fun P => L.outMomenta (φ P) K) :
  MeasureTheory.Integrable (fun P => ‖L.outMomenta (φ P) K‖ ^ 2) MeasureTheory.volume ∧
    ∫ (P : PhyslibColdAtoms.Scattering.Space3), ‖L.outMomenta (φ P) K‖ ^ 2 ≤
      PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
        (Real.exp (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖K - k • ↑n₀‖ ^ 2)) +
            A / (2 * PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * k) *
              Real.exp
                (-(PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖K‖) ^ 2))) ^
          2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `e2 : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ = PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K`
- `hA0 : 0 ≤ A`
- `hA : K ≠ 0 → ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude ‖K‖ (↑e) n‖ ≤ A`
- `co : Continuous fun P => L.outMomenta (φ P) K`

### `PhyslibColdAtoms.Scattering.integral_window_ge`

**The scattered atoms with a total momentum in the window** `|P - P₀| < w`. All but a small part `θ` of their amplitude is there.

```lean
theorem PhyslibColdAtoms.Scattering.integral_window_ge {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) {w θ : ℝ}
  (hw : 0 ≤ w) (hθ1 : θ ≤ 1)
  (hθ :
    2 * ((s₁ ^ 2 + s₂ ^ 2) / PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂) *
        Real.exp (-((s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤
      θ) :
  PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
      ((1 - θ) *
          (Real.pi * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))) /
            ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))) ^
        2 ≤
    ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball (q₁ + q₂) w,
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
- `hw : 0 ≤ w`
- `hθ1 : θ ≤ 1`
- `hθ : 2 * ((s₁ ^ 2 + s₂ ^ 2) / PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂) * Real.exp (-((s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ`
