# From a wave in space to one radial wave for each angular momentum

Module `PhyslibColdAtoms.Scattering.WeakWave`, source [`PhyslibColdAtoms/Scattering/WeakWave.lean`](../../../PhyslibColdAtoms/Scattering/WeakWave.lean).

## Overview

A wave `φ` in space solves `Δφ = W(r)φ` on average if `∫ (Δζ - Wζ) φ = 0` for every smooth `ζ` that is
zero except on a bounded region beyond the core. This needs no derivative of `φ` and no continuity of
the potential. With `ζ = τ(r)/r P_l` about any axis it gives the radial equation for the projection
`r ∫ φ(rn) P_l(n·m) dΩ`.

## Key results

* `integral_space_eq` : polar coordinates.
* `SolvesOnAverage` : the equation on average.
* `integral_projection_mul` : each projection solves its radial equation on average.

## A. Polar coordinates

### `PhyslibColdAtoms.Scattering.integrableOn_directions`

The integral over the directions, with the weight `r²`, is integrable over the distance.

```lean
theorem PhyslibColdAtoms.Scattering.integrableOn_directions.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : PhyslibColdAtoms.Scattering.Space3 → E}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  MeasureTheory.IntegrableOn
    (fun r =>
      r ^ 2 •
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          F (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle)
    (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.integral_space_eq`

An integral over space, first over the directions and then over the distance.

```lean
theorem PhyslibColdAtoms.Scattering.integral_space_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {F : PhyslibColdAtoms.Scattering.Space3 → E}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), F x =
    ∫ (r : ℝ) in Set.Ioi 0,
      r ^ 2 •
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          F (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

## B. The equation on average

### `PhyslibColdAtoms.Scattering.IsTestInSpace`

A smooth function in space that is zero except on a bounded region beyond the radius `c`.

```lean
structure PhyslibColdAtoms.Scattering.IsTestInSpace (c : ℝ) (ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ) :
  Prop
```

Definition:

```lean
structure IsTestInSpace (c : ℝ) (ζ : Space3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  beyond : tsupport ζ ⊆ {x | c < ‖x‖}
```

### `PhyslibColdAtoms.Scattering.SolvesOnAverage`

**The equation `Δφ = Wφ` on average**: `∫ (Δζ - Wζ) φ = 0` for every smooth `ζ` that is zero
except on a bounded region beyond the radius `c`.

```lean
def PhyslibColdAtoms.Scattering.SolvesOnAverage.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (W : ℝ → ℝ) (c : ℝ) (φ : PhyslibColdAtoms.Scattering.Space3 → E) : Prop
```

Definition:

```lean
def SolvesOnAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : ℝ → ℝ) (c : ℝ)
    (φ : Space3 → E) : Prop :=
  ∀ ζ, IsTestInSpace c ζ → ∫ x, ((Δ ζ) x - W ‖x‖ * ζ x) • φ x = 0
```

### `PhyslibColdAtoms.Scattering.projection`

The part of a wave along `P_l` about the axis `m`, times the distance.

```lean
def PhyslibColdAtoms.Scattering.projection (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def projection (l : ℕ) (m : Direction) (φ : Space3 → ℝ) (r : ℝ) : ℝ :=
  r * ∫ n : Direction, φ (r • (n : Space3)) * legendre l (inner ℝ (n : Space3) (m : Space3)) ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.contDiff_legendre`

```lean
theorem PhyslibColdAtoms.Scattering.contDiff_legendre (l : ℕ) :
  ContDiff ℝ (↑⊤) (PhyslibColdAtoms.Scattering.legendre l)
```

### `PhyslibColdAtoms.Scattering.cosAngle_smul`

```lean
theorem PhyslibColdAtoms.Scattering.cosAngle_smul (m n : ↑PhyslibColdAtoms.Scattering.Direction) {r : ℝ}
  (hr : 0 < r) : PhyslibColdAtoms.Scattering.cosAngle (↑m) (r • ↑n) = inner ℝ ↑n ↑m
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.IsTest.inSpace`

The test function `τ(r)/r P_l` in space.

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.inSpace {c : ℝ} {τ : ℝ → ℝ} (hc : 0 ≤ c)
  (hτ : PhyslibColdAtoms.Scattering.IsTest c τ) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.IsTestInSpace c fun x =>
    τ ‖x‖ * ‖x‖⁻¹ *
      PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle (↑m) x)
```

Hypotheses:

- `hc : 0 ≤ c`
- `hτ : PhyslibColdAtoms.Scattering.IsTest c τ`

### `PhyslibColdAtoms.Scattering.IsTest.laplacian_inSpace`

Its Laplacian.

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.laplacian_inSpace {c : ℝ} {τ : ℝ → ℝ}
  (hτ : PhyslibColdAtoms.Scattering.IsTest c τ) (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ≠ 0) :
  Laplacian.laplacian
      (fun x =>
        τ ‖x‖ * ‖x‖⁻¹ *
          PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle (↑m) x))
      x =
    (deriv (deriv τ) ‖x‖ - ↑l * (↑l + 1) / ‖x‖ ^ 2 * τ ‖x‖) * ‖x‖⁻¹ *
      PhyslibColdAtoms.Scattering.legendre l (PhyslibColdAtoms.Scattering.cosAngle (↑m) x)
```

Hypotheses:

- `hτ : PhyslibColdAtoms.Scattering.IsTest c τ`
- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.integral_projection_mul`

**Each projection solves its radial equation on average.**

```lean
theorem PhyslibColdAtoms.Scattering.integral_projection_mul {c M : ℝ} {W τ : ℝ → ℝ} (hc : 0 ≤ c)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {φ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hφ : ContinuousOn φ {x | c < ‖x‖}) (hs : PhyslibColdAtoms.Scattering.SolvesOnAverage W c φ)
  (l : ℕ) (m : ↑PhyslibColdAtoms.Scattering.Direction)
  (hτ : PhyslibColdAtoms.Scattering.IsTest c τ) :
  ∫ (r : ℝ),
      PhyslibColdAtoms.Scattering.projection l m φ r *
        (deriv (deriv τ) r - (↑l * (↑l + 1) / r ^ 2 + W r) * τ r) =
    0
```

Hypotheses:

- `hc : 0 ≤ c`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hφ : ContinuousOn φ {x | c < ‖x‖}`
- `hs : PhyslibColdAtoms.Scattering.SolvesOnAverage W c φ`
- `hτ : PhyslibColdAtoms.Scattering.IsTest c τ`

## C. What enters the averages

### `PhyslibColdAtoms.Scattering.IsTestInSpace.continuous_laplacian`

```lean
theorem PhyslibColdAtoms.Scattering.IsTestInSpace.continuous_laplacian {c : ℝ}
  {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ} (h : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ) :
  Continuous (Laplacian.laplacian ζ)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ`

### `PhyslibColdAtoms.Scattering.laplacian_eq_zero_of_notMem`

```lean
theorem PhyslibColdAtoms.Scattering.laplacian_eq_zero_of_notMem {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : x ∉ tsupport ζ) : Laplacian.laplacian ζ x = 0
```

Hypotheses:

- `hx : x ∉ tsupport ζ`

### `PhyslibColdAtoms.Scattering.IsTestInSpace.integrable`

```lean
theorem PhyslibColdAtoms.Scattering.IsTestInSpace.integrable.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {W : ℝ → ℝ} {c M : ℝ} {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {φ : PhyslibColdAtoms.Scattering.Space3 → E}
  (hφ : ContinuousOn φ {x | c < ‖x‖}) :
  MeasureTheory.Integrable (fun x => (Laplacian.laplacian ζ x - W ‖x‖ * ζ x) • φ x)
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTestInSpace c ζ`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hφ : ContinuousOn φ {x | c < ‖x‖}`
