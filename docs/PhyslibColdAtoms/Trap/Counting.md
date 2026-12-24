# Counting points under a sloping plane

Module `PhyslibColdAtoms.Trap.Counting`, source [`PhyslibColdAtoms/Trap/Counting.lean`](../../../PhyslibColdAtoms/Trap/Counting.lean).

## Overview

The levels of a harmonic trap in `d` dimensions are labelled by `n : Fin d → ℕ`, and lie
`∑ εᵢ nᵢ` above the lowest one. This file counts the labels with `∑ εᵢ nᵢ ≤ E`. It is plain
arithmetic: no volumes and no integrals are used.

## Key results

* `sum_pow_ge`, `sum_pow_le` : a sum of powers against the matching integral.
* `count_ge`, `count_le` : `Eᵈ / (d! ∏ εᵢ) ≤ count ≤ (E + ∑ εᵢ)ᵈ / (d! ∏ εᵢ)` for every `E ≥ 0`.
* `tendsto_count` : `count / Eᵈ → 1 / (d! ∏ εᵢ)` as `E → ∞`.

## A. Sums of powers

### `PhyslibColdAtoms.pow_succ_sub_le`

`a^(p+1) - b^(p+1) ≤ (p+1)(a-b) a^p` for `0 ≤ b ≤ a`.

```lean
theorem PhyslibColdAtoms.pow_succ_sub_le (p : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
  a ^ (p + 1) - b ^ (p + 1) ≤ (↑p + 1) * (a - b) * a ^ p
```

Hypotheses:

- `hb : 0 ≤ b`
- `hab : b ≤ a`

### `PhyslibColdAtoms.le_pow_succ_sub`

`(p+1)(a-b) b^p ≤ a^(p+1) - b^(p+1)` for `0 ≤ b ≤ a`.

```lean
theorem PhyslibColdAtoms.le_pow_succ_sub (p : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
  (↑p + 1) * (a - b) * b ^ p ≤ a ^ (p + 1) - b ^ (p + 1)
```

Hypotheses:

- `hb : 0 ≤ b`
- `hab : b ≤ a`

### `PhyslibColdAtoms.sum_pow_ge`

The sum of `(t - a)ᵖ` over whole `a ≤ t` is at least `∫₀ᵗ xᵖ dx`.

```lean
theorem PhyslibColdAtoms.sum_pow_ge (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
  t ^ (p + 1) / (↑p + 1) ≤ ∑ a ∈ Finset.range (⌊t⌋₊ + 1), (t - ↑a) ^ p
```

Hypotheses:

- `ht : 0 ≤ t`

### `PhyslibColdAtoms.sum_pow_le`

The sum of `(t - a + c)ᵖ` over whole `a ≤ t` is at most `(t + c + 1)ᵖ⁺¹ / (p+1)`.

```lean
theorem PhyslibColdAtoms.sum_pow_le (p : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
  ∑ a ∈ Finset.range (⌊t⌋₊ + 1), (t - ↑a + c) ^ p ≤ (t + c + 1) ^ (p + 1) / (↑p + 1)
```

Hypotheses:

- `ht : 0 ≤ t`
- `hc : 0 ≤ c`

## B. The count

### `PhyslibColdAtoms.excitation`

Energy of the label `n` above the lowest level, for quanta `εᵢ`.

```lean
def PhyslibColdAtoms.excitation {d : ℕ} (ε : Fin d → ℝ) (n : Fin d → ℕ) : ℝ
```

Definition:

```lean
def excitation (ε : Fin d → ℝ) (n : Fin d → ℕ) : ℝ := ∑ i, ε i * n i
```

### `PhyslibColdAtoms.excitation_zero`

```lean
theorem PhyslibColdAtoms.excitation_zero {d : ℕ} (ε : Fin d → ℝ) : PhyslibColdAtoms.excitation ε 0 = 0
```

### `PhyslibColdAtoms.excitation_nonneg`

```lean
theorem PhyslibColdAtoms.excitation_nonneg {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i)
  (n : Fin d → ℕ) : 0 ≤ PhyslibColdAtoms.excitation ε n
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`

### `PhyslibColdAtoms.single_le_excitation`

```lean
theorem PhyslibColdAtoms.single_le_excitation {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i)
  (n : Fin d → ℕ) (i : Fin d) : ε i * ↑(n i) ≤ PhyslibColdAtoms.excitation ε n
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`

### `PhyslibColdAtoms.excitation_pos`

Only the label `0` has no excitation energy.

```lean
theorem PhyslibColdAtoms.excitation_pos {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i)
  {n : Fin d → ℕ} (hn : n ≠ 0) : 0 < PhyslibColdAtoms.excitation ε n
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`
- `hn : n ≠ 0`

### `PhyslibColdAtoms.excitation_cons`

```lean
theorem PhyslibColdAtoms.excitation_cons {d : ℕ} (ε : Fin (d + 1) → ℝ) (n : Fin (d + 1) → ℕ) :
  PhyslibColdAtoms.excitation ε n =
    ε 0 * ↑(n 0) + PhyslibColdAtoms.excitation (Fin.tail ε) (Fin.tail n)
```

### `PhyslibColdAtoms.finite_excitation_le`

```lean
theorem PhyslibColdAtoms.finite_excitation_le {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i)
  (E : ℝ) : {n | PhyslibColdAtoms.excitation ε n ≤ E}.Finite
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`

### `PhyslibColdAtoms.count`

Number of labels with excitation energy at most `E`.

```lean
def PhyslibColdAtoms.count {d : ℕ} (ε : Fin d → ℝ) (E : ℝ) : ℕ
```

Definition:

```lean
noncomputable def count (ε : Fin d → ℝ) (E : ℝ) : ℕ := {n | excitation ε n ≤ E}.ncard
```

### `PhyslibColdAtoms.count_dim_zero`

```lean
theorem PhyslibColdAtoms.count_dim_zero (ε : Fin 0 → ℝ) {E : ℝ} (hE : 0 ≤ E) :
  PhyslibColdAtoms.count ε E = 1
```

Hypotheses:

- `hE : 0 ≤ E`

### `PhyslibColdAtoms.count_succ`

Slicing by the first label.

```lean
theorem PhyslibColdAtoms.count_succ {d : ℕ} {ε : Fin (d + 1) → ℝ} (hε : ∀ (i : Fin (d + 1)), 0 < ε i)
  {E : ℝ} :
  PhyslibColdAtoms.count ε E =
    ∑ a ∈ Finset.range (⌊E / ε 0⌋₊ + 1), PhyslibColdAtoms.count (Fin.tail ε) (E - ε 0 * ↑a)
```

Hypotheses:

- `hε : ∀ (i : Fin (d + 1)), 0 < ε i`

### `PhyslibColdAtoms.count_ge`

**Lower bound on the count**: at least the volume of the simplex under the plane.

```lean
theorem PhyslibColdAtoms.count_ge {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i) {E : ℝ}
  (hE : 0 ≤ E) : E ^ d / (↑d.factorial * ∏ i, ε i) ≤ ↑(PhyslibColdAtoms.count ε E)
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`
- `hE : 0 ≤ E`

### `PhyslibColdAtoms.count_le`

**Upper bound on the count**: at most the simplex pushed out by one quantum along each axis.

```lean
theorem PhyslibColdAtoms.count_le {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i) {E : ℝ}
  (hE : 0 ≤ E) : ↑(PhyslibColdAtoms.count ε E) ≤ (E + ∑ i, ε i) ^ d / (↑d.factorial * ∏ i, ε i)
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`
- `hE : 0 ≤ E`

### `PhyslibColdAtoms.tendsto_count`

**The count for high energies**: `count / Eᵈ → 1 / (d! ∏ εᵢ)`.

```lean
theorem PhyslibColdAtoms.tendsto_count {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ (i : Fin d), 0 < ε i) :
  Filter.Tendsto (fun E => ↑(PhyslibColdAtoms.count ε E) / E ^ d) Filter.atTop
    (nhds (1 / (↑d.factorial * ∏ i, ε i)))
```

Hypotheses:

- `hε : ∀ (i : Fin d), 0 < ε i`
