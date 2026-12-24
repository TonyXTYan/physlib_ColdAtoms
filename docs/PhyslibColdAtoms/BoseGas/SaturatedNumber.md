# The saturated number of excited atoms beyond the leading term

Module `PhyslibColdAtoms.BoseGas.SaturatedNumber`, source [`PhyslibColdAtoms/BoseGas/SaturatedNumber.lean`](../../../PhyslibColdAtoms/BoseGas/SaturatedNumber.lean).

## Overview

`excited x 1` is the largest number of atoms that the excited levels of a harmonic trap can hold,
with `xᵢ = ħωᵢ/kT`. For small `xᵢ` it is `ζ(d)/∏ xᵢ` to leading order (`tendsto_excited`). Here is
the next term, `ζ(d-1) ∑ xᵢ / (2 ∏ xᵢ)`, which comes from the spacing of the levels: each
Boltzmann sum `1/(1 - e^{-y})` is `1/y + 1/2 + …` and not only `1/y`.

## Key results

* `tendsto_excited_second` : in `d ≥ 3` dimensions, with `xᵢ = s wᵢ` and `s → 0`,
  `s^{d-1} (excited x 1 - ζ(d)/∏ xᵢ) → ζ(d-1) ∑ wᵢ / (2 ∏ wᵢ)`.
* `excited_three_ge`, `excited_three_le` : in space, for **every** `x`, the two terms are correct up
  to `(∑ xᵢ)²/∏ xᵢ` from below and `(∑ xᵢ)²/∏ xᵢ · (3/4 + log(1 + 1/min xᵢ)/4)` from above.

In the plane the next term contains a logarithm and is not treated. The sum over levels is not
replaced by an integral anywhere.

## A. One Boltzmann sum

### `PhyslibColdAtoms.inv_one_sub_exp`

```lean
theorem PhyslibColdAtoms.inv_one_sub_exp {y : ℝ} (hy : 0 < y) :
  (1 - Real.exp (-y))⁻¹ = 1 + PhyslibColdAtoms.bose y
```

Hypotheses:

- `hy : 0 < y`

### `PhyslibColdAtoms.bose_le_quadratic`

`bose y ≤ 1/(y + y²/2)`.

```lean
theorem PhyslibColdAtoms.bose_le_quadratic {y : ℝ} (hy : 0 < y) :
  PhyslibColdAtoms.bose y ≤ 1 / (y + y ^ 2 / 2)
```

Hypotheses:

- `hy : 0 < y`

### `PhyslibColdAtoms.bose_le_inv_sq`

```lean
theorem PhyslibColdAtoms.bose_le_inv_sq {y : ℝ} (hy : 0 < y) : PhyslibColdAtoms.bose y ≤ 1 / y ^ 2
```

Hypotheses:

- `hy : 0 < y`

### `PhyslibColdAtoms.tendsto_bose_sub_inv`

`1/(1 - e^{-y}) = 1/y + 1/2 + …` as `y → 0`.

```lean
theorem PhyslibColdAtoms.tendsto_bose_sub_inv :
  Filter.Tendsto (fun y => 1 + PhyslibColdAtoms.bose y - 1 / y) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (1 / 2))
```

## B. The next term in any dimension `d ≥ 3`

### `PhyslibColdAtoms.boltz_eq_prod`

```lean
theorem PhyslibColdAtoms.boltz_eq_prod {d : ℕ} {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i) {k : ℝ}
  (hk : 0 < k) : PhyslibColdAtoms.boltz x k = ∏ i, (1 + PhyslibColdAtoms.bose (k * x i))
```

Hypotheses:

- `hx : ∀ (i : Fin d), 0 < x i`
- `hk : 0 < k`

### `PhyslibColdAtoms.tendsto_excited_second`

**Second term of the saturated number**, `d ≥ 3`: with `xᵢ = s wᵢ` and `s → 0`,
`N_sat = ζ(d)/∏ xᵢ + ζ(d-1) ∑ xᵢ / (2 ∏ xᵢ) + o(s^{1-d})`.

```lean
theorem PhyslibColdAtoms.tendsto_excited_second {d : ℕ} (hd : 3 ≤ d) {w : Fin d → ℝ}
  (hw : ∀ (i : Fin d), 0 < w i) :
  Filter.Tendsto
    (fun s =>
      s ^ (d - 1) *
        (PhyslibColdAtoms.excited (fun i => s * w i) 1 - PhyslibColdAtoms.zetaSum d / ∏ i, s * w i))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((PhyslibColdAtoms.zetaSum (d - 1) * ∑ i, w i) / (2 * ∏ i, w i)))
```

Hypotheses:

- `hd : 3 ≤ d`
- `hw : ∀ (i : Fin d), 0 < w i`

## C. Bounds in space for one term of the series

### `PhyslibColdAtoms.remainder`

One term of the series in space, minus its first two parts.

```lean
def PhyslibColdAtoms.remainder (a b c : ℝ) : ℝ
```

Definition:

```lean
noncomputable def remainder (a b c : ℝ) : ℝ :=
  (1 + bose a) * (1 + bose b) * (1 + bose c) - 1 - 1 / (a * b * c) - (a + b + c) / (2 * (a * b * c))
```

### `PhyslibColdAtoms.remainder_ge`

```lean
theorem PhyslibColdAtoms.remainder_ge {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
  -((1 + (a + b + c) / 2) / (a * b * c)) ≤ PhyslibColdAtoms.remainder a b c
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hc : 0 < c`

### `PhyslibColdAtoms.remainder_nonneg`

```lean
theorem PhyslibColdAtoms.remainder_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (h : a + b + c ≤ 18 / 7) : 0 ≤ PhyslibColdAtoms.remainder a b c
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hc : 0 < c`
- `h : a + b + c ≤ 18 / 7`

### `PhyslibColdAtoms.remainder_le`

```lean
theorem PhyslibColdAtoms.remainder_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
  PhyslibColdAtoms.remainder a b c ≤ (a + b + c) ^ 2 / (4 * (a * b * c))
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hc : 0 < c`

### `PhyslibColdAtoms.remainder_le_inv_sq`

```lean
theorem PhyslibColdAtoms.remainder_le_inv_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
  PhyslibColdAtoms.remainder a b c ≤
    1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2 + (a + b + c) / (2 * (a * b * c))
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hc : 0 < c`

## D. Tails of the sums over `k`

## E. The saturated number in space, with error bounds

### `PhyslibColdAtoms.excited_three_ge`

**Lower bound**, for every trap and temperature: the excited levels can hold at least
`ζ(3)/∏ xᵢ + ζ(2) ∑ xᵢ / (2 ∏ xᵢ) - (∑ xᵢ)²/∏ xᵢ` atoms.

```lean
theorem PhyslibColdAtoms.excited_three_ge {x : Fin 3 → ℝ} (hx : ∀ (i : Fin 3), 0 < x i) :
  PhyslibColdAtoms.zetaSum 3 / ∏ i, x i + (PhyslibColdAtoms.zetaSum 2 * ∑ i, x i) / (2 * ∏ i, x i) -
      (∑ i, x i) ^ 2 / ∏ i, x i ≤
    PhyslibColdAtoms.excited x 1
```

Hypotheses:

- `hx : ∀ (i : Fin 3), 0 < x i`

### `PhyslibColdAtoms.excited_three_le`

**Upper bound**, for every trap and temperature: the excited levels can hold at most
`ζ(3)/∏ xᵢ + ζ(2) ∑ xᵢ / (2 ∏ xᵢ) + (∑ xᵢ)²/∏ xᵢ · (3/4 + log(1 + 1/m)/4)` atoms, where `m` is the
smallest `xᵢ` or anything below it.

```lean
theorem PhyslibColdAtoms.excited_three_le {x : Fin 3 → ℝ} {m : ℝ} (hm : 0 < m)
  (hmx : ∀ (i : Fin 3), m ≤ x i) :
  PhyslibColdAtoms.excited x 1 ≤
    PhyslibColdAtoms.zetaSum 3 / ∏ i, x i +
        (PhyslibColdAtoms.zetaSum 2 * ∑ i, x i) / (2 * ∏ i, x i) +
      ((∑ i, x i) ^ 2 / ∏ i, x i) * (3 / 4 + Real.log (1 + 1 / m) / 4)
```

Hypotheses:

- `hm : 0 < m`
- `hmx : ∀ (i : Fin 3), m ≤ x i`
