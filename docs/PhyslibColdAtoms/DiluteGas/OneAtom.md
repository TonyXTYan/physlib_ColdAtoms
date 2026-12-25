# A wave in a cube with a hole

Module `PhyslibColdAtoms.DiluteGas.OneAtom`, source [`PhyslibColdAtoms/DiluteGas/OneAtom.lean`](../../../PhyslibColdAtoms/DiluteGas/OneAtom.lean).

## Overview

The gap of the kinetic energy says that a wave in a cube is close to its mean if its slope is small. This file proves
it when the slope is known to be small only outside of a set of small volume, a hole, and is merely bounded in it.
In a dilute gas the hole is the union of small balls about the other atoms, where the interaction bends the wave.

## Idea

Without the square, the distance from the mean is at most the side of the cube times the mean slope, and the mean
slope sees the hole only through its volume. The step back to the square uses small cells of side `h`, in each of which
the wave is close to its own mean up to `h` times its slope. No Sobolev inequality is needed.

## Key results

* `integral_norm_sub_mean_le` : the gap without the square.
* `cube_hole_le` : **a wave in a cube with a hole.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Poincaré inequalities in punctured domains*, Ann. of Math. 158, 1067 (2003),
  for a sharper inequality of this kind, proved in another way.

## A. Without the square

### `PhyslibColdAtoms.DiluteGas.norm_sub_le_line`

On a line, two values of a function differ by at most `ℓ` times the mean slope.

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_sub_le_line {ℓ : ℝ} (hℓ : 0 < ℓ) {f f' : ℝ → ℂ}
  (hf : ∀ (x : ℝ), HasDerivAt f (f' x) x) (hf' : Continuous f') {x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
  (hy : y ∈ Set.Icc 0 ℓ) :
  ‖f x - f y‖ ≤ ℓ * ∫ (z : ℝ), ‖f' z‖ ∂PhyslibColdAtoms.DiluteGas.lineUnif ℓ
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hf : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `hf' : Continuous f'`
- `hx : x ∈ Set.Icc 0 ℓ`
- `hy : y ∈ Set.Icc 0 ℓ`

### `PhyslibColdAtoms.DiluteGas.integral_norm_sub_le`

**The gap without the square**: two points of a cube, drawn at random.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_norm_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ)
  {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hf : ContDiff ℝ 1 f) :
  ∫ (X : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∫ (Y : PhyslibColdAtoms.ManyAtoms.Pos 3),
        ‖f X - f Y‖ ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ ≤
    ℓ *
      ∑ a,
        ∫ (X : PhyslibColdAtoms.ManyAtoms.Pos 3),
          ‖PhyslibColdAtoms.ManyAtoms.partialD a f X‖ ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hf : ContDiff ℝ 1 f`

### `PhyslibColdAtoms.DiluteGas.integral_norm_sub_mean_le`

A wave in a cube differs from its mean, on average, by at most the side times the mean slope.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_norm_sub_mean_le {ℓ : ℝ} (hℓ : 0 < ℓ)
  {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hf : ContDiff ℝ 1 f) :
  ∫ (X : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
      ‖f X - ∫ (Y : PhyslibColdAtoms.ManyAtoms.Pos 3), f Y ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ‖ ≤
    ℓ *
      ∑ a,
        ∫ (X : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
          ‖PhyslibColdAtoms.ManyAtoms.partialD a f X‖
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hf : ContDiff ℝ 1 f`

### `PhyslibColdAtoms.DiluteGas.integral_norm_sq_cells_le`

A wave in a large cube, from its mean size and its slope in small cells.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_norm_sq_cells_le {h : ℝ} (hh : 0 < h) (M : ℕ)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hg : ContDiff ℝ 1 g) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h), ‖g x‖ ^ 2 ≤
    (h ^ 3)⁻¹ *
        (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h),
            ‖g x‖) ^
          2 +
      h ^ 2 / 2 *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h),
          PhyslibColdAtoms.ManyAtoms.gradSq g x
```

Hypotheses:

- `hh : 0 < h`
- `hg : ContDiff ℝ 1 g`

## B. A cube with a hole

### `PhyslibColdAtoms.DiluteGas.sq_integral_weight_le`

Cauchy-Schwarz with a weight.

```lean
theorem PhyslibColdAtoms.DiluteGas.sq_integral_weight_le {ℓ : ℝ}
  {s u : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hs : Measurable s)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1) (hu : Continuous u) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, s x * u x) ^ 2 ≤
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, s x) *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, s x * u x ^ 2
```

Hypotheses:

- `hs : Measurable s`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1`
- `hu : Continuous u`

### `PhyslibColdAtoms.DiluteGas.volume_real_cube`

```lean
theorem PhyslibColdAtoms.DiluteGas.volume_real_cube {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
  MeasureTheory.volume.real (PhyslibColdAtoms.DiluteGas.cube ℓ) = ℓ ^ 3
```

Hypotheses:

- `hℓ : 0 ≤ ℓ`

### `PhyslibColdAtoms.DiluteGas.sq_integral_hole_le`

The square of a mean over a cube, from a part `1 - s` of it and a small rest `s`.

```lean
theorem PhyslibColdAtoms.DiluteGas.sq_integral_hole_le {ℓ v : ℝ} (hℓ : 0 ≤ ℓ)
  {s u : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hs : Measurable s)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1)
  (hv : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, s x ≤ v)
  (hu : Continuous u) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, u x) ^ 2 ≤
    (2 * ℓ ^ 3 *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
          (1 - s x) * u x ^ 2) +
      2 * v * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, u x ^ 2
```

Hypotheses:

- `hℓ : 0 ≤ ℓ`
- `hs : Measurable s`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1`
- `hv : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, s x ≤ v`
- `hu : Continuous u`

### `PhyslibColdAtoms.DiluteGas.cube_hole_le`

**A wave in a cube with a hole.** The wave differs little from its mean if its slope is small outside of a
hole `s` of small volume `v`; the slope in the hole only has to be bounded. The cube is divided into cells of
side `h`, which is small as well.

```lean
theorem PhyslibColdAtoms.DiluteGas.cube_hole_le {h v : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
  {s : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hs : Measurable s)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1)
  (hv :
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h), s x ≤ v)
  {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hf : ContDiff ℝ 1 f) :
  ∃ c,
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h),
        ‖f x - c‖ ^ 2 ≤
      (6 * (↑M * h) ^ 5 / h ^ 3 *
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h),
            (1 - s x) * PhyslibColdAtoms.ManyAtoms.gradSq f x) +
        (6 * (↑M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) *
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h),
            PhyslibColdAtoms.ManyAtoms.gradSq f x
```

Hypotheses:

- `hh : 0 < h`
- `hM : 0 < M`
- `hs : Measurable s`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ s x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), s x ≤ 1`
- `hv : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * h), s x ≤ v`
- `hf : ContDiff ℝ 1 f`
