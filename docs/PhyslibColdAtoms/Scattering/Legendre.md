# Legendre polynomials

Module `PhyslibColdAtoms.Scattering.Legendre`, source [`PhyslibColdAtoms/Scattering/Legendre.lean`](../../../PhyslibColdAtoms/Scattering/Legendre.lean).

## Overview

The partial wave with angular momentum `l` of a beam along an axis depends on the direction through
the Legendre polynomial `P_l(cos ϑ)`. Mathlib has the shifted ones but not their bound, so they are
built here from `P_0 = 1` by the raising step `P_{l+1} = x P_l - (1 - x²) P_l'/(l + 1)`.

## Key results

* `legendre_ode` : `(1 - x²)P'' - 2x P' + l(l+1) P = 0`, the angular equation.
* `legendre_add_two` : the usual recurrence `(l+2) P_{l+2} = (2l+3) x P_{l+1} - (l+1) P_l`, which
  with `P_0 = 1`, `P_1 = x` shows that these are the usual polynomials.
* `legendre_neg` : `P_l(-x) = (-1)^l P_l(x)`; `legendre_one_eq` : `P_l(1) = 1`.
* `abs_legendre_le_one` : `|P_l(x)| ≤ 1` for `|x| ≤ 1`.

### `PhyslibColdAtoms.Scattering.legendreP`

The Legendre polynomials, by the raising step.

```lean
def PhyslibColdAtoms.Scattering.legendreP : ℕ → Polynomial ℝ
```

Definition:

```lean
noncomputable def legendreP : ℕ → ℝ[X]
  | 0 => 1
  | l + 1 => X * legendreP l - C ((l + 1 : ℝ)⁻¹) * ((1 - X ^ 2) * derivative (legendreP l))
```

### `PhyslibColdAtoms.Scattering.legendre`

`P_l(x)`.

```lean
def PhyslibColdAtoms.Scattering.legendre (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def legendre (l : ℕ) (x : ℝ) : ℝ := (legendreP l).eval x
```

### `PhyslibColdAtoms.Scattering.legendreP_ode_and`

```lean
theorem PhyslibColdAtoms.Scattering.legendreP_ode_and (l : ℕ) :
  (1 - Polynomial.X ^ 2) *
            Polynomial.derivative
              (Polynomial.derivative (PhyslibColdAtoms.Scattering.legendreP l)) -
          2 * Polynomial.X * Polynomial.derivative (PhyslibColdAtoms.Scattering.legendreP l) +
        ↑l * (↑l + 1) * PhyslibColdAtoms.Scattering.legendreP l =
      0 ∧
    Polynomial.derivative (PhyslibColdAtoms.Scattering.legendreP (l + 1)) =
      Polynomial.X * Polynomial.derivative (PhyslibColdAtoms.Scattering.legendreP l) +
        (↑l + 1) * PhyslibColdAtoms.Scattering.legendreP l
```

### `PhyslibColdAtoms.Scattering.legendre'`

The slope of `P_l`.

```lean
def PhyslibColdAtoms.Scattering.legendre' (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def legendre' (l : ℕ) (x : ℝ) : ℝ := (derivative (legendreP l)).eval x
```

### `PhyslibColdAtoms.Scattering.legendre''`

The second derivative of `P_l`.

```lean
def PhyslibColdAtoms.Scattering.legendre'' (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def legendre'' (l : ℕ) (x : ℝ) : ℝ := (derivative (derivative (legendreP l))).eval x
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_legendre`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_legendre (l : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.legendre l) (PhyslibColdAtoms.Scattering.legendre' l x) x
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_legendre'`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_legendre' (l : ℕ) (x : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.legendre' l) (PhyslibColdAtoms.Scattering.legendre'' l x)
    x
```

### `PhyslibColdAtoms.Scattering.continuous_legendre`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_legendre (l : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.legendre l)
```

### `PhyslibColdAtoms.Scattering.legendre_zero`

```lean
theorem PhyslibColdAtoms.Scattering.legendre_zero (x : ℝ) : PhyslibColdAtoms.Scattering.legendre 0 x = 1
```

### `PhyslibColdAtoms.Scattering.legendre_succ`

The raising step.

```lean
theorem PhyslibColdAtoms.Scattering.legendre_succ (l : ℕ) (x : ℝ) :
  PhyslibColdAtoms.Scattering.legendre (l + 1) x =
    x * PhyslibColdAtoms.Scattering.legendre l x -
      (1 - x ^ 2) * PhyslibColdAtoms.Scattering.legendre' l x / (↑l + 1)
```

### `PhyslibColdAtoms.Scattering.legendre_one`

```lean
theorem PhyslibColdAtoms.Scattering.legendre_one (x : ℝ) : PhyslibColdAtoms.Scattering.legendre 1 x = x
```

### `PhyslibColdAtoms.Scattering.legendre_ode`

**Legendre's equation**, the angular equation of a wave with angular momentum `l`.

```lean
theorem PhyslibColdAtoms.Scattering.legendre_ode (l : ℕ) (x : ℝ) :
  (1 - x ^ 2) * PhyslibColdAtoms.Scattering.legendre'' l x -
        2 * x * PhyslibColdAtoms.Scattering.legendre' l x +
      ↑l * (↑l + 1) * PhyslibColdAtoms.Scattering.legendre l x =
    0
```

### `PhyslibColdAtoms.Scattering.legendre'_succ`

```lean
theorem PhyslibColdAtoms.Scattering.legendre'_succ (l : ℕ) (x : ℝ) :
  PhyslibColdAtoms.Scattering.legendre' (l + 1) x =
    x * PhyslibColdAtoms.Scattering.legendre' l x +
      (↑l + 1) * PhyslibColdAtoms.Scattering.legendre l x
```

### `PhyslibColdAtoms.Scattering.legendre_add_two`

**The usual recurrence** `(l+2) P_{l+2} = (2l+3) x P_{l+1} - (l+1) P_l`.

```lean
theorem PhyslibColdAtoms.Scattering.legendre_add_two (l : ℕ) (x : ℝ) :
  (↑l + 2) * PhyslibColdAtoms.Scattering.legendre (l + 2) x =
    (2 * ↑l + 3) * x * PhyslibColdAtoms.Scattering.legendre (l + 1) x -
      (↑l + 1) * PhyslibColdAtoms.Scattering.legendre l x
```

### `PhyslibColdAtoms.Scattering.legendre_neg`

**Parity**: `P_l(-x) = (-1)^l P_l(x)`.

```lean
theorem PhyslibColdAtoms.Scattering.legendre_neg (l : ℕ) (x : ℝ) :
  PhyslibColdAtoms.Scattering.legendre l (-x) = (-1) ^ l * PhyslibColdAtoms.Scattering.legendre l x
```

### `PhyslibColdAtoms.Scattering.legendre_at_one`

`P_l(1) = 1`.

```lean
theorem PhyslibColdAtoms.Scattering.legendre_at_one (l : ℕ) : PhyslibColdAtoms.Scattering.legendre l 1 = 1
```

### `PhyslibColdAtoms.Scattering.abs_legendre_le_one`

**`|P_l(x)| ≤ 1`** on `[-1, 1]`: the sum `P² + (1 - x²)P'²/(l(l+1))` grows from `x = 0` to
`x = 1`, where it is `1`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_legendre_le_one (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
  |PhyslibColdAtoms.Scattering.legendre l x| ≤ 1
```

Hypotheses:

- `hx : |x| ≤ 1`
