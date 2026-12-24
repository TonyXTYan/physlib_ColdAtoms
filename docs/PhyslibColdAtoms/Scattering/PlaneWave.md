# The plane wave in partial waves

Module `PhyslibColdAtoms.Scattering.PlaneWave`, source [`PhyslibColdAtoms/Scattering/PlaneWave.lean`](../../../PhyslibColdAtoms/Scattering/PlaneWave.lean).

## Overview

Rayleigh's expansion of a plane wave,

`e^{ixt} = Σ_l (2l+1) i^l (ŝ_l(x)/x) P_l(t)` for `x > 0` and `|t| ≤ 1`,

with `ŝ_l(x)/x = j_l(x)` the spherical Bessel functions. The series is differentiated term by term:
the recurrences of `j_l` and `P_l` turn the slope of the sum into `it` times the sum, and at small
`x` only the term `l = 0` is left.

## Key results

* `abs_besS_le`, `abs_besC_le` : sizes of the free waves for every `x ≥ 0`, not only `x ≤ 1`.
* `summable_pow_div_doubleFactorial` : powers of `l` times `x^l/(2l+1)!!` are summable.
* `hasSum_planeWave` : Rayleigh's expansion.

## A. Sizes for every `x ≥ 0`

### `PhyslibColdAtoms.Scattering.doubleFactorial_odd_succ`

```lean
theorem PhyslibColdAtoms.Scattering.doubleFactorial_odd_succ (l : ℕ) :
  ↑(2 * (l + 1) + 1).doubleFactorial = (2 * ↑l + 3) * ↑(2 * l + 1).doubleFactorial
```

### `PhyslibColdAtoms.Scattering.doubleFactorial_odd_pos`

```lean
theorem PhyslibColdAtoms.Scattering.doubleFactorial_odd_pos (l : ℕ) : 0 < ↑(2 * l + 1).doubleFactorial
```

### `PhyslibColdAtoms.Scattering.factorial_le_doubleFactorial`

`l! ≤ (2l+1)!!`.

```lean
theorem PhyslibColdAtoms.Scattering.factorial_le_doubleFactorial (l : ℕ) :
  ↑l.factorial ≤ ↑(2 * l + 1).doubleFactorial
```

### `PhyslibColdAtoms.Scattering.abs_besS_le`

`|x^l ŝ_l(x)| ≤ x^{2l+1}/(2l+1)!!` for every `x ≥ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_besS_le (l : ℕ) (x : ℝ) :
  0 ≤ x → |PhyslibColdAtoms.Scattering.besS l x| ≤ x ^ (2 * l + 1) / ↑(2 * l + 1).doubleFactorial
```

Hypotheses:

- `0 ≤ x`

### `PhyslibColdAtoms.Scattering.abs_besC_succ_le`

`|x^{l+1} ĉ_{l+1}(x)| ≤ (2l+1)!! e^{x²/2}` for every `x ≥ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_besC_succ_le (l : ℕ) (x : ℝ) :
  0 ≤ x →
    |PhyslibColdAtoms.Scattering.besC (l + 1) x| ≤
      ↑(2 * l + 1).doubleFactorial * Real.exp (x ^ 2 / 2)
```

Hypotheses:

- `0 ≤ x`

### `PhyslibColdAtoms.Scattering.besC_ge`

From some `l` on, `½(2l+3)!! ≤ x^{l+2} ĉ_{l+2}(x)` for all `x` up to `X`.

```lean
theorem PhyslibColdAtoms.Scattering.besC_ge {l : ℕ} {x : ℝ} (hx : 0 ≤ x) (hl : Real.exp (x ^ 2 / 2) ≤ ↑l) :
  ↑(2 * l + 3).doubleFactorial / 2 ≤ PhyslibColdAtoms.Scattering.besC (l + 2) x
```

Hypotheses:

- `hx : 0 ≤ x`
- `hl : Real.exp (x ^ 2 / 2) ≤ ↑l`

## B. Summable bounds

### `PhyslibColdAtoms.Scattering.summable_pow_div_doubleFactorial`

Powers of `l` times `x^l/(2l+1)!!` are summable.

```lean
theorem PhyslibColdAtoms.Scattering.summable_pow_div_doubleFactorial (p : ℕ) (x : ℝ) :
  Summable fun l => (↑l + 1) ^ p * (x ^ l / ↑(2 * l + 1).doubleFactorial)
```

## C. The spherical Bessel functions

### `PhyslibColdAtoms.Scattering.sphBessel`

`j_l(x) = ŝ_l(x)/x`.

```lean
def PhyslibColdAtoms.Scattering.sphBessel (l : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sphBessel (l : ℕ) (x : ℝ) : ℝ := freeS l x / x
```

### `PhyslibColdAtoms.Scattering.abs_sphBessel_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_sphBessel_le (l : ℕ) {x : ℝ} (hx : 0 < x) :
  |PhyslibColdAtoms.Scattering.sphBessel l x| ≤ x ^ l / ↑(2 * l + 1).doubleFactorial
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.hasDerivAt_sphBessel`

`(2l+1) j_l' = l j_{l-1} - (l+1) j_{l+1}`.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_sphBessel (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.sphBessel l)
    ((↑l * PhyslibColdAtoms.Scattering.sphBessel (l - 1) x -
        (↑l + 1) * PhyslibColdAtoms.Scattering.sphBessel (l + 1) x) /
      (2 * ↑l + 1))
    x
```

Hypotheses:

- `hx : x ≠ 0`

## D. Rayleigh's expansion

### `PhyslibColdAtoms.Scattering.planeTerm`

One term of the expansion, `(2l+1) i^l j_l(x) P_l(t)`.

```lean
def PhyslibColdAtoms.Scattering.planeTerm (t : ℝ) (l : ℕ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def planeTerm (l : ℕ) (x : ℝ) : ℂ :=
  (2 * l + 1) * Complex.I ^ l * (sphBessel l x * legendre l t : ℝ)
```

### `PhyslibColdAtoms.Scattering.planeTerm'`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.planeTerm' (t : ℝ) (l : ℕ) (x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def planeTerm' (l : ℕ) (x : ℝ) : ℂ :=
  Complex.I ^ l * ((l * sphBessel (l - 1) x - (l + 1) * sphBessel (l + 1) x) * legendre l t : ℝ)
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_planeTerm`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_planeTerm (t : ℝ) (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
  HasDerivAt (PhyslibColdAtoms.Scattering.planeTerm t l)
    (PhyslibColdAtoms.Scattering.planeTerm' t l x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.norm_planeTerm_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_planeTerm_le {t : ℝ} (ht : |t| ≤ 1) (l : ℕ) {x : ℝ} (hx : 0 < x) :
  ‖PhyslibColdAtoms.Scattering.planeTerm t l x‖ ≤
    2 * ((↑l + 1) ^ 1 * (x ^ l / ↑(2 * l + 1).doubleFactorial))
```

Hypotheses:

- `ht : |t| ≤ 1`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.summable_planeTerm`

```lean
theorem PhyslibColdAtoms.Scattering.summable_planeTerm {t : ℝ} (ht : |t| ≤ 1) {x : ℝ} (hx : 0 < x) :
  Summable fun l => PhyslibColdAtoms.Scattering.planeTerm t l x
```

Hypotheses:

- `ht : |t| ≤ 1`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.norm_planeTerm'_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_planeTerm'_le {t : ℝ} (ht : |t| ≤ 1) (l : ℕ) {x X : ℝ} (hx : 0 < x)
  (hX : x ≤ X) (h1 : 1 ≤ X) :
  ‖PhyslibColdAtoms.Scattering.planeTerm' t l x‖ ≤
    (2 * X + 2) * ((↑l + 1) ^ 2 * (X ^ l / ↑(2 * l + 1).doubleFactorial))
```

Hypotheses:

- `ht : |t| ≤ 1`
- `hx : 0 < x`
- `hX : x ≤ X`
- `h1 : 1 ≤ X`

### `PhyslibColdAtoms.Scattering.tsum_planeTerm'`

The slope of the sum is `it` times the sum.

```lean
theorem PhyslibColdAtoms.Scattering.tsum_planeTerm' {t : ℝ} (ht : |t| ≤ 1) {x : ℝ} (hx : 0 < x) :
  ∑' (l : ℕ), PhyslibColdAtoms.Scattering.planeTerm' t l x =
    Complex.I * ↑t * ∑' (l : ℕ), PhyslibColdAtoms.Scattering.planeTerm t l x
```

Hypotheses:

- `ht : |t| ≤ 1`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.tendsto_tsum_planeTerm`

At small `x` only the term `l = 0` is left.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_tsum_planeTerm {t : ℝ} (ht : |t| ≤ 1) :
  Filter.Tendsto (fun x => ∑' (l : ℕ), PhyslibColdAtoms.Scattering.planeTerm t l x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
```

Hypotheses:

- `ht : |t| ≤ 1`

### `PhyslibColdAtoms.Scattering.hasSum_planeWave`

**Rayleigh's expansion**: `e^{ixt} = Σ_l (2l+1) i^l j_l(x) P_l(t)` for `x > 0`, `|t| ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_planeWave {t : ℝ} (ht : |t| ≤ 1) {x : ℝ} (hx : 0 < x) :
  HasSum (fun l => PhyslibColdAtoms.Scattering.planeTerm t l x) (Complex.exp (Complex.I * ↑(x * t)))
```

Hypotheses:

- `ht : |t| ≤ 1`
- `hx : 0 < x`
