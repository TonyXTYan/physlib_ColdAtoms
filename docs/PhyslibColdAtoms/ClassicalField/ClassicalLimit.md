# Which modes may be treated as a classical field

Module `PhyslibColdAtoms.ClassicalField.ClassicalLimit`, source [`PhyslibColdAtoms/ClassicalField/ClassicalLimit.lean`](../../../PhyslibColdAtoms/ClassicalField/ClassicalLimit.lean).

## Overview

In thermal equilibrium a level with `x = (E - μ)/kT` holds `1/(eˣ - 1)` atoms on average. A classical
field gives `1/x` (`Modes.mean_normSq_ideal`). This file compares the two, without interactions.

## Key results

* `classical_sub_bose` : the classical value is too large, by less than half an atom, at every `x`.
* `classical_rel_error` : in a mode with `n` atoms the relative error is below `1/(2n)`, so `n ≥ 1/(2r)`
  is enough for an error below `r`.
* `inv_le_bose_add_half`, `bose_add_half_le` : `1/x` is much closer to `n + 1/2`, off by at most `x/12`.
  So `|c|²` stands for the number of atoms plus one half, as in the Wigner representation.
* `sum_classical_sub_bose` : with `M` modes the total is too large by less than `M/2` atoms.
* `variance_rel_error` : the classical variance `n²` misses the fraction `1/(1 + n)` of `n² + n`.
* `not_summable_classical` : without a cutoff the classical total is infinite as soon as the levels
  contain a sequence that rises at most linearly, as in any harmonic trap.

### `PhyslibColdAtoms.ClassicalField.classical_sub_bose`

**The classical occupation is too large by less than half an atom.**

```lean
theorem PhyslibColdAtoms.ClassicalField.classical_sub_bose {x : ℝ} (hx : 0 < x) :
  0 < 1 / x - PhyslibColdAtoms.bose x ∧ 1 / x - PhyslibColdAtoms.bose x < 1 / 2
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.ClassicalField.classical_rel_error`

**The relative error in a mode with `n` atoms is below `1/(2n)`.**

```lean
theorem PhyslibColdAtoms.ClassicalField.classical_rel_error {x : ℝ} (hx : 0 < x) :
  (1 / x - PhyslibColdAtoms.bose x) / PhyslibColdAtoms.bose x < 1 / (2 * PhyslibColdAtoms.bose x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.ClassicalField.classical_rel_error_lt`

A mode with at least `1/(2r)` atoms has a relative error below `r`.

```lean
theorem PhyslibColdAtoms.ClassicalField.classical_rel_error_lt {x : ℝ} (hx : 0 < x) {r : ℝ} (hr : 0 < r)
  (hn : 1 / (2 * r) ≤ PhyslibColdAtoms.bose x) :
  (1 / x - PhyslibColdAtoms.bose x) / PhyslibColdAtoms.bose x < r
```

Hypotheses:

- `hx : 0 < x`
- `hr : 0 < r`
- `hn : 1 / (2 * r) ≤ PhyslibColdAtoms.bose x`

### `PhyslibColdAtoms.ClassicalField.inv_le_bose_add_half`

`1/x < n + 1/2`.

```lean
theorem PhyslibColdAtoms.ClassicalField.inv_le_bose_add_half {x : ℝ} (hx : 0 < x) :
  1 / x < PhyslibColdAtoms.bose x + 1 / 2
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.ClassicalField.bose_add_half_le`

**The classical value stands for `n + 1/2`**: `n + 1/2 ≤ 1/x + x/12`.

```lean
theorem PhyslibColdAtoms.ClassicalField.bose_add_half_le {x : ℝ} (hx : 0 < x) :
  PhyslibColdAtoms.bose x + 1 / 2 ≤ 1 / x + x / 12
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.ClassicalField.sum_classical_sub_bose`

**`M` modes hold less than `M/2` atoms too many** in the classical field.

```lean
theorem PhyslibColdAtoms.ClassicalField.sum_classical_sub_bose.{u_1} {ι : Type u_1} (s : Finset ι)
  (hs : s.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) :
  0 < ∑ i ∈ s, 1 / x i - ∑ i ∈ s, PhyslibColdAtoms.bose (x i) ∧
    ∑ i ∈ s, 1 / x i - ∑ i ∈ s, PhyslibColdAtoms.bose (x i) < ↑s.card / 2
```

Hypotheses:

- `hs : s.Nonempty`
- `hx : ∀ i ∈ s, 0 < x i`

### `PhyslibColdAtoms.ClassicalField.variance_rel_error`

**Fluctuations**: the variance of the occupation is `n(1 + n)`, and the classical `n²` misses the
fraction `1/(1 + n)` of it.

```lean
theorem PhyslibColdAtoms.ClassicalField.variance_rel_error {x : ℝ} (hx : 0 < x) :
  (PhyslibColdAtoms.bose x * (1 + PhyslibColdAtoms.bose x) - PhyslibColdAtoms.bose x ^ 2) /
      (PhyslibColdAtoms.bose x * (1 + PhyslibColdAtoms.bose x)) =
    1 / (1 + PhyslibColdAtoms.bose x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.ClassicalField.not_summable_classical`

**A classical field needs a cutoff**: if some sequence of levels rises at most linearly, the
classical occupations add up to infinity.

```lean
theorem PhyslibColdAtoms.ClassicalField.not_summable_classical {x : ℕ → ℝ} (hx : ∀ (n : ℕ), 0 < x n)
  {a b : ℝ} (h : ∀ (n : ℕ), x n ≤ a * ↑n + b) : ¬Summable fun n => 1 / x n
```

Hypotheses:

- `hx : ∀ (n : ℕ), 0 < x n`
- `h : ∀ (n : ℕ), x n ≤ a * ↑n + b`
