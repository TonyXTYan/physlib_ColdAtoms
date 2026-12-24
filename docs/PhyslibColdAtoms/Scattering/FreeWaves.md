# The free waves of every angular momentum

Module `PhyslibColdAtoms.Scattering.FreeWaves`, source [`PhyslibColdAtoms/Scattering/FreeWaves.lean`](../../../PhyslibColdAtoms/Scattering/FreeWaves.lean).

## Overview

A free particle with angular momentum `l` has the radial equation `f'' = (l(l+1)/x² - 1) f`, with
`x = kr`. Its two solutions are written here as `ŝ_l = x^{-l} S_l` and `ĉ_l = x^{-l} C_l`, where

`S_0 = sin`, `C_0 = cos`, `S_l(x) = ∫₀ˣ t S_{l-1}(t) dt`, `C_l(x) = (2l-1)!! + ∫₀ˣ t C_{l-1}(t) dt`.

In the usual notation `ŝ_l = x j_l(x)` and `ĉ_l = -x y_l(x)`, the spherical Bessel functions.

## Key results

* `hasDerivAt_freeS`, `hasDerivAt_freeS'` : they solve the equation, and so does every combination;
  `freeS_mul_freeC'_sub` : `ŝ ĉ' - ŝ' ĉ = -1`.
* `tendsto_freeS`, `tendsto_freeC` : far away they are `sin(x - lπ/2)` and `cos(x - lπ/2)`.
* `freeS_le`, `freeS_nonneg`, `freeS'_nonneg` : `0 ≤ ŝ_l ≤ x^{l+1}/(2l+1)!!`, growing, for
  `0 < x ≤ 1`.
* `free_match_le` : a wave with `x u' ≥ u > 0` at some `x ≤ 1`, or `u = 0` there, is nearly all `ŝ_l`:
  its part `ĉ_l` is smaller by the factor `x^{2l+1}/((2l+1)!!(2l-1)!!)`, for `l ≥ 1`.

## A. The waves times `x^l`

### `PhyslibColdAtoms.Scattering.besS`

`x^l ŝ_l(x)`.

```lean
def PhyslibColdAtoms.Scattering.besS : ℕ → ℝ → ℝ
```

Definition:

```lean
noncomputable def besS : ℕ → ℝ → ℝ
  | 0 => Real.sin
  | l + 1 => fun x => ∫ t in (0 : ℝ)..x, t * besS l t
```

### `PhyslibColdAtoms.Scattering.besC`

`x^l ĉ_l(x)`.

```lean
def PhyslibColdAtoms.Scattering.besC : ℕ → ℝ → ℝ
```

Definition:

```lean
noncomputable def besC : ℕ → ℝ → ℝ
  | 0 => Real.cos
  | l + 1 => fun x => ((2 * l + 1)‼ : ℕ) + ∫ t in (0 : ℝ)..x, t * besC l t
```

### `PhyslibColdAtoms.Scattering.continuous_besS`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_besS (l : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.besS l)
```

### `PhyslibColdAtoms.Scattering.continuous_besC`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_besC (l : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.besC l)
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_besS_succ`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_besS_succ (l : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.besS (l + 1)) (x * PhyslibColdAtoms.Scattering.besS l x) x
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_besC_succ`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_besC_succ (l : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.besC (l + 1)) (x * PhyslibColdAtoms.Scattering.besC l x) x
```

### `PhyslibColdAtoms.Scattering.besS_one`

`S_{l+2} = (2l+3) S_{l+1} - x² S_l`, and `S_1 = sin x - x cos x`.

```lean
theorem PhyslibColdAtoms.Scattering.besS_one (x : ℝ) :
  PhyslibColdAtoms.Scattering.besS 1 x = Real.sin x - x * Real.cos x
```

### `PhyslibColdAtoms.Scattering.besC_one`

```lean
theorem PhyslibColdAtoms.Scattering.besC_one (x : ℝ) :
  PhyslibColdAtoms.Scattering.besC 1 x = Real.cos x + x * Real.sin x
```

### `PhyslibColdAtoms.Scattering.besS_add_two`

```lean
theorem PhyslibColdAtoms.Scattering.besS_add_two (l : ℕ) (x : ℝ) :
  PhyslibColdAtoms.Scattering.besS (l + 2) x =
    (2 * ↑l + 3) * PhyslibColdAtoms.Scattering.besS (l + 1) x -
      x ^ 2 * PhyslibColdAtoms.Scattering.besS l x
```

### `PhyslibColdAtoms.Scattering.besC_zero`

```lean
theorem PhyslibColdAtoms.Scattering.besC_zero (l : ℕ) :
  PhyslibColdAtoms.Scattering.besC (l + 1) 0 = ↑(2 * l + 1).doubleFactorial
```

### `PhyslibColdAtoms.Scattering.besC_add_two`

```lean
theorem PhyslibColdAtoms.Scattering.besC_add_two (l : ℕ) (x : ℝ) :
  PhyslibColdAtoms.Scattering.besC (l + 2) x =
    (2 * ↑l + 3) * PhyslibColdAtoms.Scattering.besC (l + 1) x -
      x ^ 2 * PhyslibColdAtoms.Scattering.besC l x
```

## B. The free waves

### `PhyslibColdAtoms.Scattering.freeS`

**The free wave `ŝ_l = x j_l(x)`**, regular at the origin.

```lean
def PhyslibColdAtoms.Scattering.freeS (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeS (l : ℕ) (x : ℝ) : ℝ := besS l x / x ^ l
```

### `PhyslibColdAtoms.Scattering.freeC`

**The free wave `ĉ_l = -x y_l(x)`**, singular at the origin for `l ≥ 1`.

```lean
def PhyslibColdAtoms.Scattering.freeC (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeC (l : ℕ) (x : ℝ) : ℝ := besC l x / x ^ l
```

### `PhyslibColdAtoms.Scattering.freeS'`

Slope of `freeS`.

```lean
def PhyslibColdAtoms.Scattering.freeS' : ℕ → ℝ → ℝ
```

Definition:

```lean
noncomputable def freeS' : ℕ → ℝ → ℝ
  | 0 => Real.cos
  | l + 1 => fun x => freeS l x - (l + 1) / x * freeS (l + 1) x
```

### `PhyslibColdAtoms.Scattering.freeC'`

Slope of `freeC`.

```lean
def PhyslibColdAtoms.Scattering.freeC' : ℕ → ℝ → ℝ
```

Definition:

```lean
noncomputable def freeC' : ℕ → ℝ → ℝ
  | 0 => fun x => -Real.sin x
  | l + 1 => fun x => freeC l x - (l + 1) / x * freeC (l + 1) x
```

### `PhyslibColdAtoms.Scattering.freeS_zero`

```lean
theorem PhyslibColdAtoms.Scattering.freeS_zero : PhyslibColdAtoms.Scattering.freeS 0 = Real.sin
```

### `PhyslibColdAtoms.Scattering.freeC_zero`

```lean
theorem PhyslibColdAtoms.Scattering.freeC_zero : PhyslibColdAtoms.Scattering.freeC 0 = Real.cos
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeS`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeS (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeS l) (PhyslibColdAtoms.Scattering.freeS' l x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeC`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeC (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeC l) (PhyslibColdAtoms.Scattering.freeC' l x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.freeS_add_two`

`x ŝ_{l+2} = (2l+3) ŝ_{l+1} - x ŝ_l`.

```lean
theorem PhyslibColdAtoms.Scattering.freeS_add_two (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  x * PhyslibColdAtoms.Scattering.freeS (l + 2) x =
    (2 * ↑l + 3) * PhyslibColdAtoms.Scattering.freeS (l + 1) x -
      x * PhyslibColdAtoms.Scattering.freeS l x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.freeC_add_two`

```lean
theorem PhyslibColdAtoms.Scattering.freeC_add_two (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  x * PhyslibColdAtoms.Scattering.freeC (l + 2) x =
    (2 * ↑l + 3) * PhyslibColdAtoms.Scattering.freeC (l + 1) x -
      x * PhyslibColdAtoms.Scattering.freeC l x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.freeS'_eq`

The other form of the slope: `ŝ_l' = (l+1)/x ŝ_l - ŝ_{l+1}`.

```lean
theorem PhyslibColdAtoms.Scattering.freeS'_eq (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  PhyslibColdAtoms.Scattering.freeS' l x =
    (↑l + 1) / x * PhyslibColdAtoms.Scattering.freeS l x -
      PhyslibColdAtoms.Scattering.freeS (l + 1) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.freeC'_eq`

```lean
theorem PhyslibColdAtoms.Scattering.freeC'_eq (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  PhyslibColdAtoms.Scattering.freeC' l x =
    (↑l + 1) / x * PhyslibColdAtoms.Scattering.freeC l x -
      PhyslibColdAtoms.Scattering.freeC (l + 1) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeS'`

**The free radial equation** `f'' = (l(l+1)/x² - 1) f` for `ŝ_l`.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeS' (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeS' l)
    ((↑l * (↑l + 1) / x ^ 2 - 1) * PhyslibColdAtoms.Scattering.freeS l x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeC'`

The same for `ĉ_l`.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeC' (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeC' l)
    ((↑l * (↑l + 1) / x ^ 2 - 1) * PhyslibColdAtoms.Scattering.freeC l x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.freeS_mul_freeC'_sub`

The two waves are independent: `ŝ ĉ' - ŝ' ĉ = -1`.

```lean
theorem PhyslibColdAtoms.Scattering.freeS_mul_freeC'_sub (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  PhyslibColdAtoms.Scattering.freeS l x * PhyslibColdAtoms.Scattering.freeC' l x -
      PhyslibColdAtoms.Scattering.freeS' l x * PhyslibColdAtoms.Scattering.freeC l x =
    -1
```

Hypotheses:

- `hx : x ≠ 0`

## C. Far away

### `PhyslibColdAtoms.Scattering.tendsto_free`

Values and slopes far away: the waves of `l` are those of `l - 1`, a quarter turn later.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_free (l : ℕ) :
  (Filter.Tendsto
        (fun x => PhyslibColdAtoms.Scattering.freeS l x - Real.sin (x - ↑l * (Real.pi / 2)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun x => PhyslibColdAtoms.Scattering.freeS' l x - Real.cos (x - ↑l * (Real.pi / 2)))
        Filter.atTop (nhds 0)) ∧
    Filter.Tendsto
        (fun x => PhyslibColdAtoms.Scattering.freeC l x - Real.cos (x - ↑l * (Real.pi / 2)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun x => PhyslibColdAtoms.Scattering.freeC' l x + Real.sin (x - ↑l * (Real.pi / 2)))
        Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.tendsto_freeS`

**Far away `ŝ_l` is `sin(x - lπ/2)`.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_freeS (l : ℕ) :
  Filter.Tendsto
    (fun x => PhyslibColdAtoms.Scattering.freeS l x - Real.sin (x - ↑l * (Real.pi / 2)))
    Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.tendsto_freeC`

**Far away `ĉ_l` is `cos(x - lπ/2)`.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_freeC (l : ℕ) :
  Filter.Tendsto
    (fun x => PhyslibColdAtoms.Scattering.freeC l x - Real.cos (x - ↑l * (Real.pi / 2)))
    Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.tendsto_freeS'`

Far away the slope of `ŝ_l` is `cos(x - lπ/2)`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_freeS' (l : ℕ) :
  Filter.Tendsto
    (fun x => PhyslibColdAtoms.Scattering.freeS' l x - Real.cos (x - ↑l * (Real.pi / 2)))
    Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.tendsto_freeC'`

Far away the slope of `ĉ_l` is `-sin(x - lπ/2)`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_freeC' (l : ℕ) :
  Filter.Tendsto
    (fun x => PhyslibColdAtoms.Scattering.freeC' l x + Real.sin (x - ↑l * (Real.pi / 2)))
    Filter.atTop (nhds 0)
```

## D. Sizes for `x ≤ 1`

### `PhyslibColdAtoms.Scattering.besS_bounds`

`0 ≤ S_l ≤ x^{2l+1}/(2l+1)!!`, and `l S_l ≤ x² S_{l-1}`.

```lean
theorem PhyslibColdAtoms.Scattering.besS_bounds (l : ℕ) (x : ℝ) :
  x ∈ Set.Icc 0 1 →
    0 ≤ PhyslibColdAtoms.Scattering.besS l x ∧
      PhyslibColdAtoms.Scattering.besS l x ≤ x ^ (2 * l + 1) / ↑(2 * l + 1).doubleFactorial
```

Hypotheses:

- `x ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.besS_succ_le`

`(l+1) S_l ≥ S_{l+1}` for `x ≤ 1`: the wave `ŝ_l` grows.

```lean
theorem PhyslibColdAtoms.Scattering.besS_succ_le (l : ℕ) (x : ℝ) :
  x ∈ Set.Icc 0 1 →
    PhyslibColdAtoms.Scattering.besS (l + 1) x ≤ (↑l + 1) * PhyslibColdAtoms.Scattering.besS l x
```

Hypotheses:

- `x ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.besC_bounds`

`(2l-1)!! ≤ C_l ≤ (3/2) (2l-1)!!`; here for `l + 1`.

```lean
theorem PhyslibColdAtoms.Scattering.besC_bounds (l : ℕ) (x : ℝ) :
  x ∈ Set.Icc 0 1 →
    ↑(2 * l + 1).doubleFactorial ≤ PhyslibColdAtoms.Scattering.besC (l + 1) x ∧
      PhyslibColdAtoms.Scattering.besC (l + 1) x ≤ 3 / 2 * ↑(2 * l + 1).doubleFactorial ∧
        0 ≤ PhyslibColdAtoms.Scattering.besC l x ∧
          x ^ 2 * PhyslibColdAtoms.Scattering.besC l x ≤ ↑(2 * l + 1).doubleFactorial
```

Hypotheses:

- `x ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.freeS_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.freeS_nonneg {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ) :
  0 ≤ PhyslibColdAtoms.Scattering.freeS l x
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`

### `PhyslibColdAtoms.Scattering.freeS_le`

`ŝ_l ≤ x^{l+1}/(2l+1)!!`.

```lean
theorem PhyslibColdAtoms.Scattering.freeS_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ) :
  PhyslibColdAtoms.Scattering.freeS l x ≤ x ^ (l + 1) / ↑(2 * l + 1).doubleFactorial
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`

### `PhyslibColdAtoms.Scattering.mul_freeS_succ_le`

`x ŝ_{l+1} ≤ (l+1) ŝ_l`.

```lean
theorem PhyslibColdAtoms.Scattering.mul_freeS_succ_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ) :
  x * PhyslibColdAtoms.Scattering.freeS (l + 1) x ≤ (↑l + 1) * PhyslibColdAtoms.Scattering.freeS l x
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`

### `PhyslibColdAtoms.Scattering.freeS'_nonneg`

`ŝ_l` grows.

```lean
theorem PhyslibColdAtoms.Scattering.freeS'_nonneg {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ) :
  0 ≤ PhyslibColdAtoms.Scattering.freeS' l x
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`

### `PhyslibColdAtoms.Scattering.le_freeC_combination`

Lower bound at the edge, for `l + 1` in place of `l`:
`max(P, l u) (2l-1)!! ≤ x^l (P ĉ_l - u x ĉ_l')` when `0 ≤ u ≤ P`.

```lean
theorem PhyslibColdAtoms.Scattering.le_freeC_combination {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ)
  {u P : ℝ} (hu : 0 ≤ u) (hP : u ≤ P) :
  max P ((↑l + 1) * u) * ↑(2 * l + 1).doubleFactorial ≤
    x ^ (l + 1) *
      (P * PhyslibColdAtoms.Scattering.freeC (l + 1) x -
        u * (x * PhyslibColdAtoms.Scattering.freeC' (l + 1) x))
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`
- `hu : 0 ≤ u`
- `hP : u ≤ P`

### `PhyslibColdAtoms.Scattering.abs_freeS_combination_le`

Upper bound at the edge: `|u x ŝ_l' - P ŝ_l| ≤ max(P, l u) x^{l+1}/(2l+1)!!` when
`0 ≤ u ≤ P`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_freeS_combination_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ)
  {u P : ℝ} (hu : 0 ≤ u) (hP : u ≤ P) :
  |u * (x * PhyslibColdAtoms.Scattering.freeS' l x) - P * PhyslibColdAtoms.Scattering.freeS l x| ≤
    max P (↑l * u) * (x ^ (l + 1) / ↑(2 * l + 1).doubleFactorial)
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`
- `hu : 0 ≤ u`
- `hP : u ≤ P`

### `PhyslibColdAtoms.Scattering.free_match_le`

**Matching at the edge**, for `l + 1` in place of `l`. A wave with the value `u` and the slope
`P/x` at `x ≤ 1`, with `u² ≤ uP`, has a part `ĉ_l` that is smaller than its part `ŝ_l` by the factor
`x^{2l+1}/((2l+1)!!(2l-1)!!)`.

```lean
theorem PhyslibColdAtoms.Scattering.free_match_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (l : ℕ) {u P : ℝ}
  (h : u ^ 2 ≤ u * P) (h0 : u ≠ 0 ∨ P ≠ 0) :
  P * PhyslibColdAtoms.Scattering.freeC (l + 1) x -
        u * (x * PhyslibColdAtoms.Scattering.freeC' (l + 1) x) ≠
      0 ∧
    |u * (x * PhyslibColdAtoms.Scattering.freeS' (l + 1) x) -
          P * PhyslibColdAtoms.Scattering.freeS (l + 1) x| ≤
      x ^ (2 * l + 3) / (↑(2 * l + 3).doubleFactorial * ↑(2 * l + 1).doubleFactorial) *
        |P * PhyslibColdAtoms.Scattering.freeC (l + 1) x -
            u * (x * PhyslibColdAtoms.Scattering.freeC' (l + 1) x)|
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`
- `h : u ^ 2 ≤ u * P`
- `h0 : u ≠ 0 ∨ P ≠ 0`
