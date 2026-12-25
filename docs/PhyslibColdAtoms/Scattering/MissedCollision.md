# Two Gaussian atoms that miss each other

Module `PhyslibColdAtoms.Scattering.MissedCollision`, source [`PhyslibColdAtoms/Scattering/MissedCollision.lean`](../../../PhyslibColdAtoms/Scattering/MissedCollision.lean).

## Overview

The two atoms start as Gaussian packets about any two places `x₁`, `x₂`, so they may pass each other at a distance, or come to the
collision at different times. The relative wave then has the phase `e^{-iK·(x₁ - x₂)}`. It turns over the beam's spread of directions, and
fewer atoms scatter.

## Key results

* `integral_beam_spread` : the mean of `|e - m|²` in a Gaussian beam.
* `norm_integral_beam_ge` : how much of the beam's sum over the directions is left with such a phase.
* `twoAtomsAt`, `isPairWave_twoAtomsAt` : the wave of the two atoms.
* `twoAtomsAt_window` : the scattered atoms in the window.
* `norm_integral_twoAtomsAt_ge` : **the scattered amplitude keeps at least the part `1 - ν`** for
  `|x₁ - x₂|² ≤ 2ν(s₁² + s₂²)(1 - w/k)`, for each total momentum in the window `|P - P₀| < w`.

## Hypotheses

Those of `TwoGaussians`. The places are those of the free packets at the time `t = 0`.

## A. A beam with a phase

### `PhyslibColdAtoms.Scattering.integral_beam_spread`

The mean of `|e - m|²` in a Gaussian beam over all directions is at most `1/y`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_beam_spread {y : ℝ} (hy : 0 < y)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  y *
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖↑e - ↑m‖ ^ 2 * Real.exp (-(y * ‖↑e - ↑m‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      Real.exp (-(y * ‖↑e - ↑m‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hy : 0 < y`

### `PhyslibColdAtoms.Scattering.norm_integral_beam_ge`

**A beam with a phase that turns with the direction** keeps most of its sum: at least the part `1 - |r|²/(2y)`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_integral_beam_ge {y : ℝ} (hy : 0 < y)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) (r : PhyslibColdAtoms.Scattering.Space3) :
  (1 - ‖r‖ ^ 2 / (2 * y)) *
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        Real.exp (-(y * ‖↑e - ↑m‖ ^ 2)) ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        ↑(Real.exp (-(y * ‖↑e - ↑m‖ ^ 2))) *
          Complex.exp (-(Complex.I * ↑(inner ℝ r ↑e))) ∂PhyslibColdAtoms.Scattering.solidAngle‖
```

Hypotheses:

- `hy : 0 < y`

## B. The two atoms

### `PhyslibColdAtoms.Scattering.twoAtomsAt`

**Two Gaussian atoms about the places `x₁`, `x₂`**, with the mean momenta `q₁`, `q₂` and the widths `1/s₁`, `1/s₂` in the momenta.

```lean
def PhyslibColdAtoms.Scattering.twoAtomsAt (s₁ s₂ μ₁ μ₂ : ℝ)
  (q₁ q₂ x₁ x₂ P K : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def twoAtomsAt (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ x₁ x₂ P K : Space3) : ℂ :=
  gaussianPacket s₁ q₁ x₁ (μ₁ • P + K) * gaussianPacket s₂ q₂ x₂ (μ₂ • P - K)
```

### `PhyslibColdAtoms.Scattering.twoAtomsAt_zero`

Both atoms about the origin.

```lean
theorem PhyslibColdAtoms.Scattering.twoAtomsAt_zero (s₁ s₂ μ₁ μ₂ : ℝ)
  (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ 0 0 =
    PhyslibColdAtoms.Scattering.twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂
```

### `PhyslibColdAtoms.Scattering.twoAtomsAt_eq`

The places give a phase for the total momentum and one for the relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.twoAtomsAt_eq {s₁ s₂ μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ = 1)
  (q₁ q₂ x₁ x₂ P K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P K =
    Complex.exp (-(Complex.I * ↑(inner ℝ P (μ₁ • x₁ + μ₂ • x₂)))) *
      (↑(PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K) *
        Complex.exp (-(Complex.I * ↑(inner ℝ (x₁ - x₂) K))))
```

Hypotheses:

- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.norm_twoAtomsAt`

The places don't change how many atoms have each momentum.

```lean
theorem PhyslibColdAtoms.Scattering.norm_twoAtomsAt {s₁ s₂ μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ = 1)
  (q₁ q₂ x₁ x₂ P K : PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P K‖ =
    PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K
```

Hypotheses:

- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.continuous_twoAtomsAt`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_twoAtomsAt {s₁ s₂ μ₁ μ₂ : ℝ}
  (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) :
  Continuous fun y => PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ y.1 y.2
```

### `PhyslibColdAtoms.Scattering.isPairWave_twoAtomsAt`

**Two Gaussian atoms about any two places are a pair wave.**

```lean
theorem PhyslibColdAtoms.Scattering.isPairWave_twoAtomsAt {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.IsPairWave MeasureTheory.volume
    (PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂)
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.integrable_twoAtomsAt_sum`

The number of scattered atoms can be summed over the total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_twoAtomsAt_sum {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) (k : ℝ) :
  MeasureTheory.Integrable
    (fun P =>
      ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P
              (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
        2)
    MeasureTheory.volume
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`

### `PhyslibColdAtoms.Scattering.pairAmp_ray`

For each total momentum the atoms on the sphere are a Gaussian beam about a direction of their own.

```lean
theorem PhyslibColdAtoms.Scattering.pairAmp_ray {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  {P c : PhyslibColdAtoms.Scattering.Space3}
  (hc : c = k • ↑n₀ + ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)))
  {m : ↑PhyslibColdAtoms.Scattering.Direction} (hm : c = ‖c‖ • ↑m) :
  ∃ C,
    0 < C ∧
      ∀ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • ↑e) =
          C * Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * k * ‖c‖ * ‖↑e - ↑m‖ ^ 2))
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `hc : c = k • ↑n₀ + ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂))`
- `hm : c = ‖c‖ • ↑m`

### `PhyslibColdAtoms.Scattering.norm_integral_twoAtomsAt_ge`

**What a missed collision costs the scattered atoms**, for a total momentum in the window: their amplitude keeps at least the part
`1 - ν`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_integral_twoAtomsAt_ge {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁)
  (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ}
  (hk : 0 < k) {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀)
  (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {w ν : ℝ} (hν : 0 ≤ ν)
  (hx : x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k))
  {P : PhyslibColdAtoms.Scattering.Space3} (hP : ‖P - (q₁ + q₂)‖ ≤ w) :
  (1 - ν) *
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        PhyslibColdAtoms.Scattering.pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P
          (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P
          (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `hμ₁ : 0 ≤ μ₁`
- `hμ₂ : 0 ≤ μ₂`
- `hν : 0 ≤ ν`
- `hx : x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)`
- `hP : ‖P - (q₁ + q₂)‖ ≤ w`

### `PhyslibColdAtoms.Scattering.twoAtomsAt_window`

**The scattered atoms in the window** `|P - P₀| < w`, for atoms that miss each other.

```lean
theorem PhyslibColdAtoms.Scattering.twoAtomsAt_window {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
  (hμ : μ₁ + μ₂ = 1) (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3) {k : ℝ} (hk : 0 < k)
  {n₀ : ↑PhyslibColdAtoms.Scattering.Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀) (hμ₁ : 0 ≤ μ₁)
  (hμ₂ : 0 ≤ μ₂) {w ν θ : ℝ} (hν : 0 ≤ ν) (hν1 : ν < 1)
  (hx : x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) (hw : 0 ≤ w)
  (hθ1 : θ ≤ 1)
  (hθ :
    2 * ((s₁ ^ 2 + s₂ ^ 2) / PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂) *
        Real.exp (-((s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤
      θ) :
  (∀ᵐ (P :
      PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict (Metric.ball (q₁ + q₂) w),
      ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P
              (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
        1 / (1 - ν) *
          ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖) ∧
    PhyslibColdAtoms.Scattering.pairNumber s₁ s₂ μ₁ μ₂ *
        ((1 - ν) * (1 - θ) *
            (Real.pi * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))) /
              ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))) ^
          2 ≤
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in Metric.ball (q₁ + q₂) w,
        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
              PhyslibColdAtoms.Scattering.twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P
                (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
          2
```

Hypotheses:

- `h₁ : 0 < s₁`
- `h₂ : 0 < s₂`
- `hμ : μ₁ + μ₂ = 1`
- `hk : 0 < k`
- `hq : μ₂ • q₁ - μ₁ • q₂ = k • ↑n₀`
- `hμ₁ : 0 ≤ μ₁`
- `hμ₂ : 0 ≤ μ₂`
- `hν : 0 ≤ ν`
- `hν1 : ν < 1`
- `hx : x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)`
- `hw : 0 ≤ w`
- `hθ1 : θ ≤ 1`
- `hθ : 2 * ((s₁ ^ 2 + s₂ ^ 2) / PhyslibColdAtoms.Scattering.relativeWidthSq s₁ s₂ μ₁ μ₂) * Real.exp (-((s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ`
