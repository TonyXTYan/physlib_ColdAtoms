# How large a free wave can be

Module `PhyslibColdAtoms.Scattering.FreeEnvelope`, source [`PhyslibColdAtoms/Scattering/FreeEnvelope.lean`](../../../PhyslibColdAtoms/Scattering/FreeEnvelope.lean).

## Overview

Every free radial wave with angular momentum `l` is `g = A ŝ_l + B ĉ_l`. Far away it is a sine with
the size `√(A² + B²)`. Here its value at a finite `x = kr` is bounded by that size, for every `l` at
once and without any property of Bessel functions beyond their equation.

The tool is the sum `g'² + (1 - l(l+1)/x²) g²`, which grows with `x` and tends to `A² + B²`. Outside
the turning point `x² = l(l+1)` it bounds `g`. Inside, a wave that grows there cannot be larger than
at the turning point, and it is smaller by a power of `x²/l(l+1)`.

## Key results

* `energy_le` : `g'² + (1 - λ/x²) g² ≤ A² + B²` with `λ = l(l+1)`.
* `sq_le_turning` : `g² ≤ 4√λ (A² + B²)` for `x² ≥ λ`, and for `x² ≤ λ` if `g` grows there.
* `sq_le_envelope` : **`g² ≤ 320 x⁴/λ^{3/2} (A² + B²)`** for all `x ≥ 1` under the same condition.
  The sum over all `l ≥ 1` with the weights `2l + 1` is finite.
* `sq_le_near` : `g² ≤ (25/4) x^{2l+2}/((2l+1)!!)² (A² + B²)` for `x ≤ 1` if `x g' ≥ g > 0`.

### `PhyslibColdAtoms.Scattering.freeMix`

The free wave `A ŝ_l + B ĉ_l`.

```lean
def PhyslibColdAtoms.Scattering.freeMix (l : ℕ) (A B x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeMix (l : ℕ) (A B x : ℝ) : ℝ := A * freeS l x + B * freeC l x
```

### `PhyslibColdAtoms.Scattering.freeMix'`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.freeMix' (l : ℕ) (A B x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeMix' (l : ℕ) (A B x : ℝ) : ℝ := A * freeS' l x + B * freeC' l x
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeMix`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeMix {l : ℕ} {A B x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeMix l A B)
    (PhyslibColdAtoms.Scattering.freeMix' l A B x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeMix'`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeMix' {l : ℕ} {A B x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeMix' l A B)
    ((↑l * (↑l + 1) / x ^ 2 - 1) * PhyslibColdAtoms.Scattering.freeMix l A B x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.freeMix_neg`

```lean
theorem PhyslibColdAtoms.Scattering.freeMix_neg {l : ℕ} {A B x : ℝ} :
  PhyslibColdAtoms.Scattering.freeMix l (-A) (-B) x = -PhyslibColdAtoms.Scattering.freeMix l A B x
```

### `PhyslibColdAtoms.Scattering.freeMix'_neg`

```lean
theorem PhyslibColdAtoms.Scattering.freeMix'_neg {l : ℕ} {A B x : ℝ} :
  PhyslibColdAtoms.Scattering.freeMix' l (-A) (-B) x = -PhyslibColdAtoms.Scattering.freeMix' l A B x
```

## A. The sum that only grows

### `PhyslibColdAtoms.Scattering.freeEnergy`

`g'² + (1 - λ/x²) g²`.

```lean
def PhyslibColdAtoms.Scattering.freeEnergy (l : ℕ) (A B x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeEnergy (l : ℕ) (A B x : ℝ) : ℝ :=
  freeMix' l A B x ^ 2 + (1 - l * (l + 1) / x ^ 2) * freeMix l A B x ^ 2
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_freeEnergy`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_freeEnergy {l : ℕ} {A B x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.freeEnergy l A B)
    (2 * (↑l * (↑l + 1)) / x ^ 3 * PhyslibColdAtoms.Scattering.freeMix l A B x ^ 2) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.monotoneOn_freeEnergy`

```lean
theorem PhyslibColdAtoms.Scattering.monotoneOn_freeEnergy {l : ℕ} {A B : ℝ} :
  MonotoneOn (PhyslibColdAtoms.Scattering.freeEnergy l A B) (Set.Ioi 0)
```

### `PhyslibColdAtoms.Scattering.tendsto_freeEnergy`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_freeEnergy {l : ℕ} {A B : ℝ} :
  Filter.Tendsto (PhyslibColdAtoms.Scattering.freeEnergy l A B) Filter.atTop (nhds (A ^ 2 + B ^ 2))
```

### `PhyslibColdAtoms.Scattering.energy_le`

**`g'² + (1 - λ/x²) g² ≤ A² + B²`** at every `x > 0`.

```lean
theorem PhyslibColdAtoms.Scattering.energy_le {l : ℕ} {A B x : ℝ} (hx : 0 < x) :
  PhyslibColdAtoms.Scattering.freeMix' l A B x ^ 2 +
      (1 - ↑l * (↑l + 1) / x ^ 2) * PhyslibColdAtoms.Scattering.freeMix l A B x ^ 2 ≤
    A ^ 2 + B ^ 2
```

Hypotheses:

- `hx : 0 < x`

## B. Beyond the turning point

### `PhyslibColdAtoms.Scattering.abs_slope_le`

Beyond the turning point the slope is bounded.

```lean
theorem PhyslibColdAtoms.Scattering.abs_slope_le {l : ℕ} {A B x : ℝ} (hx : 0 < x)
  (h : ↑l * (↑l + 1) ≤ x ^ 2) : |PhyslibColdAtoms.Scattering.freeMix' l A B x| ≤ √(A ^ 2 + B ^ 2)
```

Hypotheses:

- `hx : 0 < x`
- `h : ↑l * (↑l + 1) ≤ x ^ 2`

### `PhyslibColdAtoms.Scattering.sq_le_beyond`

At a distance of one beyond the turning point, and further out.

```lean
theorem PhyslibColdAtoms.Scattering.sq_le_beyond {l : ℕ} {A B x s : ℝ} (hs : 0 ≤ s)
  (hl : s ^ 2 = ↑l * (↑l + 1)) (hx : s + 1 ≤ x) :
  PhyslibColdAtoms.Scattering.freeMix l A B x ^ 2 ≤ (s + 2) / 2 * (A ^ 2 + B ^ 2)
```

Hypotheses:

- `hs : 0 ≤ s`
- `hl : s ^ 2 = ↑l * (↑l + 1)`
- `hx : s + 1 ≤ x`

### `PhyslibColdAtoms.Scattering.sq_le_from_turning`

From the turning point on, `g² ≤ (s + 4)(A² + B²)` with `s² = λ`.

```lean
theorem PhyslibColdAtoms.Scattering.sq_le_from_turning {l : ℕ} {A B x s : ℝ} (hs : 0 < s)
  (hl : s ^ 2 = ↑l * (↑l + 1)) (hx : s ≤ x) :
  PhyslibColdAtoms.Scattering.freeMix l A B x ^ 2 ≤ (s + 4) * (A ^ 2 + B ^ 2)
```

Hypotheses:

- `hs : 0 < s`
- `hl : s ^ 2 = ↑l * (↑l + 1)`
- `hx : s ≤ x`

## C. Before the turning point

### `PhyslibColdAtoms.Scattering.cosh_mul_le`

A wave with `g'' = w g`, `w ≥ κ² ≥ 0`, that starts with `g, g' ≥ 0` stays above
`g(x) cosh(κ(y - x))`.

```lean
theorem PhyslibColdAtoms.Scattering.cosh_mul_le {g g' w : ℝ → ℝ} {κ a b : ℝ}
  (h1 : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y)
  (h2 : ∀ y ∈ Set.Icc a b, HasDerivAt g' (w y * g y) y) (hw : ∀ y ∈ Set.Icc a b, κ ^ 2 ≤ w y)
  (g0 : 0 < g a) (g0' : 0 ≤ g' a) (y : ℝ) : y ∈ Set.Icc a b → g a * Real.cosh (κ * (y - a)) ≤ g y
```

Hypotheses:

- `h1 : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y`
- `h2 : ∀ y ∈ Set.Icc a b, HasDerivAt g' (w y * g y) y`
- `hw : ∀ y ∈ Set.Icc a b, κ ^ 2 ≤ w y`
- `g0 : 0 < g a`
- `g0' : 0 ≤ g' a`
- `y ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.sq_mul_cosh_le`

A wave that grows before the turning point is not larger than later, up to the turning
point.

```lean
theorem PhyslibColdAtoms.Scattering.sq_mul_cosh_le {l : ℕ} {A B x y s κ : ℝ} (hl : s ^ 2 = ↑l * (↑l + 1))
  (hx : 0 < x) (hxy : x ≤ y) (hw : κ ^ 2 ≤ s ^ 2 / y ^ 2 - 1)
  (hg :
    0 ≤
      PhyslibColdAtoms.Scattering.freeMix l A B x * PhyslibColdAtoms.Scattering.freeMix' l A B x) :
  (PhyslibColdAtoms.Scattering.freeMix l A B x * Real.cosh (κ * (y - x))) ^ 2 ≤
    PhyslibColdAtoms.Scattering.freeMix l A B y ^ 2
```

Hypotheses:

- `hl : s ^ 2 = ↑l * (↑l + 1)`
- `hx : 0 < x`
- `hxy : x ≤ y`
- `hw : κ ^ 2 ≤ s ^ 2 / y ^ 2 - 1`
- `hg : 0 ≤ PhyslibColdAtoms.Scattering.freeMix l A B x * PhyslibColdAtoms.Scattering.freeMix' l A B x`

### `PhyslibColdAtoms.Scattering.sq_le_turning`

**`g² ≤ 4√λ (A² + B²)`** beyond the turning point, and before it where the wave grows.

```lean
theorem PhyslibColdAtoms.Scattering.sq_le_turning {l : ℕ} {A B x s : ℝ} (hl0 : 1 ≤ l) (hs : 0 < s)
  (hl : s ^ 2 = ↑l * (↑l + 1)) (hx : 0 < x)
  (hg :
    s ≤ x ∨
      0 ≤
        PhyslibColdAtoms.Scattering.freeMix l A B x *
          PhyslibColdAtoms.Scattering.freeMix' l A B x) :
  PhyslibColdAtoms.Scattering.freeMix l A B x ^ 2 ≤ 4 * s * (A ^ 2 + B ^ 2)
```

Hypotheses:

- `hl0 : 1 ≤ l`
- `hs : 0 < s`
- `hl : s ^ 2 = ↑l * (↑l + 1)`
- `hx : 0 < x`
- `hg : s ≤ x ∨ 0 ≤ PhyslibColdAtoms.Scattering.freeMix l A B x * PhyslibColdAtoms.Scattering.freeMix' l A B x`

### `PhyslibColdAtoms.Scattering.nine_tenths_sq_le_cosh`

`cosh z ≥ (9/10) z²`.

```lean
theorem PhyslibColdAtoms.Scattering.nine_tenths_sq_le_cosh (z : ℝ) : 9 / 10 * z ^ 2 ≤ Real.cosh z
```

### `PhyslibColdAtoms.Scattering.sq_le_envelope`

**One bound for all angular momenta**: `g² ≤ 320 x⁴/λ^{3/2} (A² + B²)` for `x ≥ 1`, beyond the
turning point or where the wave grows.

```lean
theorem PhyslibColdAtoms.Scattering.sq_le_envelope {l : ℕ} {A B x s : ℝ} (hl0 : 1 ≤ l) (hs : 0 < s)
  (hl : s ^ 2 = ↑l * (↑l + 1)) (hx : 1 ≤ x)
  (hg :
    s ≤ x ∨
      0 ≤
        PhyslibColdAtoms.Scattering.freeMix l A B x *
          PhyslibColdAtoms.Scattering.freeMix' l A B x) :
  PhyslibColdAtoms.Scattering.freeMix l A B x ^ 2 ≤ 320 * x ^ 4 / s ^ 3 * (A ^ 2 + B ^ 2)
```

Hypotheses:

- `hl0 : 1 ≤ l`
- `hs : 0 < s`
- `hl : s ^ 2 = ↑l * (↑l + 1)`
- `hx : 1 ≤ x`
- `hg : s ≤ x ∨ 0 ≤ PhyslibColdAtoms.Scattering.freeMix l A B x * PhyslibColdAtoms.Scattering.freeMix' l A B x`

## D. Close to the axis

### `PhyslibColdAtoms.Scattering.sq_le_near`

**For `x ≤ 1`** a wave with `x g' ≥ g > 0` (or `g = 0`) is nearly all `ŝ_l`, so
`g² ≤ (25/4) x^{2l+2}/((2l+1)!!)² (A² + B²)`; here for `l + 1` in place of `l`.

```lean
theorem PhyslibColdAtoms.Scattering.sq_le_near {A B x : ℝ} (l : ℕ) (hx : 0 < x) (hx1 : x ≤ 1)
  (hg :
    PhyslibColdAtoms.Scattering.freeMix (l + 1) A B x ^ 2 ≤
      PhyslibColdAtoms.Scattering.freeMix (l + 1) A B x *
        (x * PhyslibColdAtoms.Scattering.freeMix' (l + 1) A B x)) :
  PhyslibColdAtoms.Scattering.freeMix (l + 1) A B x ^ 2 ≤
    25 / 4 * x ^ (2 * l + 4) / ↑(2 * l + 3).doubleFactorial ^ 2 * (A ^ 2 + B ^ 2)
```

Hypotheses:

- `hx : 0 < x`
- `hx1 : x ≤ 1`
- `hg : PhyslibColdAtoms.Scattering.freeMix (l + 1) A B x ^ 2 ≤ PhyslibColdAtoms.Scattering.freeMix (l + 1) A B x * (x * PhyslibColdAtoms.Scattering.freeMix' (l + 1) A B x)`
