# The partial waves do not mix over the directions

Module `PhyslibColdAtoms.Scattering.LegendreProjections`, source [`PhyslibColdAtoms/Scattering/LegendreProjections.lean`](../../../PhyslibColdAtoms/Scattering/LegendreProjections.lean).

## Overview

Two beams along `m` and `e` have the partial waves `P_l(n·m)` and `P_l(n·e)` in the direction `n`. Over
all directions `n` only waves with the same `l` have something in common.

The proof turns the frame about `m`: an average of `P_l(n·e)` with a weight in `n·m` solves Legendre's
equation in the angle between `m` and `e` (`hasDerivAt_axisAverage'`), and this equation has only one
solution that is regular at `e = m` (`eq_zero_of_angular`).

## Key results

* `integral_mul_legendre` : `∫ g(n·m) P_l(n·e) dΩ(n) = (∫ g(n·m) P_l(n·m) dΩ(n)) P_l(m·e)`, for any
  continuous `g` (the formula of Funk and Hecke in space).
* `integral_legendre_mul_of_ne` : `∫ P_j(n·m) P_l(n·e) dΩ(n) = 0` for `j ≠ l`.
* `integral_legendre_mul_self` : `∫ P_l(n·m) P_l(n·e) dΩ(n) = 4π/(2l+1) P_l(m·e)`.

## A. Frames

### `PhyslibColdAtoms.Scattering.exists_frame`

A frame with two given perpendicular axes.

```lean
theorem PhyslibColdAtoms.Scattering.exists_frame {m w : PhyslibColdAtoms.Scattering.Space3} (hm : ‖m‖ = 1)
  (hw : ‖w‖ = 1) (h : inner ℝ m w = 0) : ∃ b, b 0 = m ∧ b 1 = w
```

Hypotheses:

- `hm : ‖m‖ = 1`
- `hw : ‖w‖ = 1`
- `h : inner ℝ m w = 0`

### `PhyslibColdAtoms.Scattering.exists_frame_angle`

Every direction is in the plane of a frame that starts with a given one.

```lean
theorem PhyslibColdAtoms.Scattering.exists_frame_angle (m e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∃ b, ∃ θ ∈ Set.Icc 0 Real.pi, b 0 = ↑m ∧ ↑e = Real.cos θ • b 0 + Real.sin θ • b 1
```

### `PhyslibColdAtoms.Scattering.coord`

The components of a direction in a frame.

```lean
def PhyslibColdAtoms.Scattering.coord
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (i : Fin 3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℝ
```

Definition:

```lean
noncomputable def coord (b : OrthonormalBasis (Fin 3) ℝ Space3) (i : Fin 3) (n : Direction) : ℝ :=
  inner ℝ (n : Space3) (b i)
```

### `PhyslibColdAtoms.Scattering.coord_def`

```lean
theorem PhyslibColdAtoms.Scattering.coord_def
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (i : Fin 3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.coord b i n = inner ℝ (↑n) (b i)
```

### `PhyslibColdAtoms.Scattering.continuous_coord`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_coord
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (i : Fin 3) :
  Continuous (PhyslibColdAtoms.Scattering.coord b i)
```

### `PhyslibColdAtoms.Scattering.sum_coord_sq`

```lean
theorem PhyslibColdAtoms.Scattering.sum_coord_sq
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.coord b 0 n ^ 2 + PhyslibColdAtoms.Scattering.coord b 1 n ^ 2 +
      PhyslibColdAtoms.Scattering.coord b 2 n ^ 2 =
    1
```

### `PhyslibColdAtoms.Scattering.integral_frame`

An integral over all directions is the same in every frame.

```lean
theorem PhyslibColdAtoms.Scattering.integral_frame
  (b b' : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (F : ℝ → ℝ → ℝ → ℝ) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      F (PhyslibColdAtoms.Scattering.coord b 0 n) (PhyslibColdAtoms.Scattering.coord b 1 n)
        (PhyslibColdAtoms.Scattering.coord b 2 n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      F (PhyslibColdAtoms.Scattering.coord b' 0 n) (PhyslibColdAtoms.Scattering.coord b' 1 n)
        (PhyslibColdAtoms.Scattering.coord b' 2 n) ∂PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.exists_frame_turn`

The frame turned about its first axis.

```lean
theorem PhyslibColdAtoms.Scattering.exists_frame_turn
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (ψ : ℝ) :
  ∃ b',
    b' 0 = b 0 ∧
      b' 1 = Real.cos ψ • b 1 + Real.sin ψ • b 2 ∧ b' 2 = -Real.sin ψ • b 1 + Real.cos ψ • b 2
```

## B. Derivatives of integrals over the directions

### `PhyslibColdAtoms.Scattering.hasDerivAt_integral_direction`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_integral_direction
  {F F' : ℝ → ↑PhyslibColdAtoms.Scattering.Direction → ℝ} (hF : ∀ (s : ℝ), Continuous (F s))
  (hF' : Continuous fun y => F' y.1 y.2)
  (h :
    ∀ (s : ℝ) (n : ↑PhyslibColdAtoms.Scattering.Direction), HasDerivAt (fun s => F s n) (F' s n) s)
  (s : ℝ) :
  HasDerivAt
    (fun s =>
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), F s n ∂PhyslibColdAtoms.Scattering.solidAngle)
    (∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), F' s n ∂PhyslibColdAtoms.Scattering.solidAngle)
    s
```

Hypotheses:

- `hF : ∀ (s : ℝ), Continuous (F s)`
- `hF' : Continuous fun y => F' y.1 y.2`
- `h : ∀ (s : ℝ) (n : ↑PhyslibColdAtoms.Scattering.Direction), HasDerivAt (fun s => F s n) (F' s n) s`

### `PhyslibColdAtoms.Scattering.continuous_legendre'`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_legendre' (l : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.legendre' l)
```

### `PhyslibColdAtoms.Scattering.continuous_legendre''`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_legendre'' (l : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.legendre'' l)
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_turn_value`

The slope of an average along a turn, for the value of a function.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_turn_value
  {g x y : ↑PhyslibColdAtoms.Scattering.Direction → ℝ} {p p' : ℝ → ℝ} (hg : Continuous g)
  (hx : Continuous x) (hy : Continuous y) (hp' : Continuous p')
  (h : ∀ (u : ℝ), HasDerivAt p (p' u) u) (s : ℝ) :
  HasDerivAt
    (fun s =>
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        g n * p (Real.cos s * x n + Real.sin s * y n) ∂PhyslibColdAtoms.Scattering.solidAngle)
    (∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      g n *
        ((-Real.sin s * x n + Real.cos s * y n) *
          p' (Real.cos s * x n + Real.sin s * y n)) ∂PhyslibColdAtoms.Scattering.solidAngle)
    s
```

Hypotheses:

- `hg : Continuous g`
- `hx : Continuous x`
- `hy : Continuous y`
- `hp' : Continuous p'`
- `h : ∀ (u : ℝ), HasDerivAt p (p' u) u`

### `PhyslibColdAtoms.Scattering.hasDerivAt_turn_slope`

The slope of an average along a turn, for the slope of a function.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_turn_slope
  {g w x y : ↑PhyslibColdAtoms.Scattering.Direction → ℝ} {p p' : ℝ → ℝ} (a : ℝ) (hg : Continuous g)
  (hw : Continuous w) (hx : Continuous x) (hy : Continuous y) (hp' : Continuous p')
  (h : ∀ (u : ℝ), HasDerivAt p (p' u) u) (s : ℝ) :
  HasDerivAt
    (fun s =>
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        g n *
          ((-Real.sin s * x n + Real.cos s * y n) *
            p
              (w n +
                a * (Real.cos s * x n + Real.sin s * y n))) ∂PhyslibColdAtoms.Scattering.solidAngle)
    (∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      g n *
        ((-Real.cos s * x n - Real.sin s * y n) *
            p (w n + a * (Real.cos s * x n + Real.sin s * y n)) +
          a * (-Real.sin s * x n + Real.cos s * y n) ^ 2 *
            p'
              (w n +
                a * (Real.cos s * x n + Real.sin s * y n))) ∂PhyslibColdAtoms.Scattering.solidAngle)
    s
```

Hypotheses:

- `hg : Continuous g`
- `hw : Continuous w`
- `hx : Continuous x`
- `hy : Continuous y`
- `hp' : Continuous p'`
- `h : ∀ (u : ℝ), HasDerivAt p (p' u) u`

## C. The angular equation for an average

### `PhyslibColdAtoms.Scattering.integral_turn_axis`

Turning about the first axis changes nothing.

```lean
theorem PhyslibColdAtoms.Scattering.integral_turn_axis {f : ℝ → ℝ} (hf : Continuous f)
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (θ : ℝ) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      f (PhyslibColdAtoms.Scattering.coord b 0 n) *
        (PhyslibColdAtoms.Scattering.coord b 1 n *
          PhyslibColdAtoms.Scattering.legendre' l
            (Real.cos θ * PhyslibColdAtoms.Scattering.coord b 0 n +
              Real.sin θ *
                PhyslibColdAtoms.Scattering.coord b 1 n)) ∂PhyslibColdAtoms.Scattering.solidAngle =
    Real.sin θ *
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        f (PhyslibColdAtoms.Scattering.coord b 0 n) *
          (PhyslibColdAtoms.Scattering.coord b 2 n ^ 2 *
            PhyslibColdAtoms.Scattering.legendre'' l
              (Real.cos θ * PhyslibColdAtoms.Scattering.coord b 0 n +
                Real.sin θ *
                  PhyslibColdAtoms.Scattering.coord b 1 n)) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.axisAverage`

The average of `P_l` over the directions, with a weight that depends on the angle to the first axis.

```lean
def PhyslibColdAtoms.Scattering.axisAverage (f : ℝ → ℝ)
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def axisAverage (f : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space3) (l : ℕ) (θ : ℝ) : ℝ :=
  ∫ n : Direction, f (coord b 0 n) *
    legendre l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n) ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.axisAverage'`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.axisAverage' (f : ℝ → ℝ)
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def axisAverage' (f : ℝ → ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space3) (l : ℕ) (θ : ℝ) : ℝ :=
  ∫ n : Direction, f (coord b 0 n) *
    ((-Real.sin θ * coord b 0 n + Real.cos θ * coord b 1 n) *
    legendre' l (Real.cos θ * coord b 0 n + Real.sin θ * coord b 1 n)) ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_axisAverage`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_axisAverage {f : ℝ → ℝ} (hf : Continuous f)
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (θ : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.axisAverage f b l)
    (PhyslibColdAtoms.Scattering.axisAverage' f b l θ) θ
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.hasDerivAt_axisAverage'`

**The average solves the angular equation.**

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_axisAverage' {f : ℝ → ℝ} (hf : Continuous f)
  (b : OrthonormalBasis (Fin 3) ℝ PhyslibColdAtoms.Scattering.Space3) (l : ℕ) {θ : ℝ}
  (hθ : Real.sin θ ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.axisAverage' f b l)
    (-(Real.cos θ / Real.sin θ) * PhyslibColdAtoms.Scattering.axisAverage' f b l θ -
      ↑l * (↑l + 1) * PhyslibColdAtoms.Scattering.axisAverage f b l θ)
    θ
```

Hypotheses:

- `hf : Continuous f`
- `hθ : Real.sin θ ≠ 0`

## D. Its only regular solution

### `PhyslibColdAtoms.Scattering.eq_zero_of_angular`

A regular solution of the angular equation that starts at zero is zero.

```lean
theorem PhyslibColdAtoms.Scattering.eq_zero_of_angular {D D' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
  (h : ∀ (θ : ℝ), HasDerivAt D (D' θ) θ)
  (h' : ∀ (θ : ℝ), Real.sin θ ≠ 0 → HasDerivAt D' (-(Real.cos θ / Real.sin θ) * D' θ - c * D θ) θ)
  (hcD : Continuous D') (h0 : D 0 = 0) (h0' : D' 0 = 0) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
  D θ = 0
```

Hypotheses:

- `hc : 0 ≤ c`
- `h : ∀ (θ : ℝ), HasDerivAt D (D' θ) θ`
- `h' : ∀ (θ : ℝ), Real.sin θ ≠ 0 → HasDerivAt D' (-(Real.cos θ / Real.sin θ) * D' θ - c * D θ) θ`
- `hcD : Continuous D'`
- `h0 : D 0 = 0`
- `h0' : D' 0 = 0`
- `hθ : θ ∈ Set.Icc 0 Real.pi`

## E. The projections

### `PhyslibColdAtoms.Scattering.integral_mul_legendre`

**A weight that depends on the angle to one axis only keeps every partial wave** (Funk and Hecke):
`∫ g(n·m) P_l(n·e) dΩ(n) = (∫ g(n·m) P_l(n·m) dΩ(n)) P_l(m·e)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_mul_legendre {f : ℝ → ℝ} (hf : Continuous f) (l : ℕ)
  (m e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      f (inner ℝ ↑n ↑m) *
        PhyslibColdAtoms.Scattering.legendre l
          (inner ℝ ↑n ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle =
    (∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
        f (inner ℝ ↑n ↑m) *
          PhyslibColdAtoms.Scattering.legendre l
            (inner ℝ ↑n ↑m) ∂PhyslibColdAtoms.Scattering.solidAngle) *
      PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑m ↑e)
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.integral_axis_eq`

An average that depends on the angle to one axis only is the same for every axis.

```lean
theorem PhyslibColdAtoms.Scattering.integral_axis_eq (g : ℝ → ℝ)
  (m e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      g (inner ℝ ↑n ↑m) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      g (inner ℝ ↑n ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle
```

### `PhyslibColdAtoms.Scattering.exists_direction_inner`

There is a direction at every angle to a given one.

```lean
theorem PhyslibColdAtoms.Scattering.exists_direction_inner (m : ↑PhyslibColdAtoms.Scattering.Direction)
  {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) : ∃ e, inner ℝ ↑m ↑e = t
```

Hypotheses:

- `ht : t ∈ Set.Icc (-1) 1`

### `PhyslibColdAtoms.Scattering.integral_legendre_mul_axis`

Two different partial waves have nothing in common along one axis.

```lean
theorem PhyslibColdAtoms.Scattering.integral_legendre_mul_axis {j l : ℕ} (hjl : j ≠ l)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.legendre j (inner ℝ ↑n ↑m) *
        PhyslibColdAtoms.Scattering.legendre l
          (inner ℝ ↑n ↑m) ∂PhyslibColdAtoms.Scattering.solidAngle =
    0
```

Hypotheses:

- `hjl : j ≠ l`

### `PhyslibColdAtoms.Scattering.integral_legendre_sq`

`∫ P_l(n·m)² dΩ(n) = 4π/(2l+1)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_legendre_sq (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑m) *
        PhyslibColdAtoms.Scattering.legendre l
          (inner ℝ ↑n ↑m) ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi / (2 * ↑l + 1)
```

### `PhyslibColdAtoms.Scattering.integral_legendre_mul_of_ne`

**Different partial waves do not mix over the directions**: `∫ P_j(n·m) P_l(n·e) dΩ(n) = 0`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_legendre_mul_of_ne {j l : ℕ} (hjl : j ≠ l)
  (m e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.legendre j (inner ℝ ↑n ↑m) *
        PhyslibColdAtoms.Scattering.legendre l
          (inner ℝ ↑n ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle =
    0
```

Hypotheses:

- `hjl : j ≠ l`

### `PhyslibColdAtoms.Scattering.integral_legendre_mul_self`

**One partial wave repeats itself**: `∫ P_l(n·m) P_l(n·e) dΩ(n) = 4π/(2l+1) P_l(m·e)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_legendre_mul_self (l : ℕ)
  (m e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑m) *
        PhyslibColdAtoms.Scattering.legendre l
          (inner ℝ ↑n ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi / (2 * ↑l + 1) * PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑m ↑e)
```
