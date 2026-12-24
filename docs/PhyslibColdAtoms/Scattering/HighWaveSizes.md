# The size of a wave of large angular momentum

Module `PhyslibColdAtoms.Scattering.HighWaveSizes`, source [`PhyslibColdAtoms/Scattering/HighWaveSizes.lean`](../../../PhyslibColdAtoms/Scattering/HighWaveSizes.lean).

## Overview

`HighWaves` shows that a wave of large angular momentum grows up to the turning point `σ²/k`, with
`σ⁴ = l(l+1)`. Here its size is given in terms of its amplitude `n` far away, for `|U| ≤ D/r⁶`:
`|u| ≤ 3σn` everywhere, `u ≤ (r/r_h)¹⁰ 3σn` up to half the turning point `r_h`, and
`|u - A ŝ_l(kr)|` at most of the order `n D k⁴/σ⁷`.

## Key results

* `HighWave.factors_le` : beyond the turning point `A² + B²` changes by a factor of `2` at most.
* `HighWave.value_le`, `HighWave.value_le_pow` : the size of the wave.
* `HighWave.factor_change_le` : how much the two factors change.
* `HighWave.abs_sub_free_le` : the distance to the free wave.

### `PhyslibColdAtoms.Scattering.TailWave.abs_sub_free_le`

Below the turning point a wave differs from a free wave by at most the differences at the two
ends and the force between them.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.abs_sub_free_le {U : ℝ → ℝ} {l : ℕ} {k a b : ℝ} {u p : ℝ → ℝ}
  (hT : PhyslibColdAtoms.Scattering.TailWave U l k a u p) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b)
  (hb : (k * b) ^ 2 ≤ ↑l * (↑l + 1)) (A : ℝ) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
  (hU : ∀ x ∈ Set.Ioo a b, |U x * u x| ≤ m)
  (h1 : |u a - A * PhyslibColdAtoms.Scattering.freeS l (k * a)| ≤ M)
  (h2 : |u b - A * PhyslibColdAtoms.Scattering.freeS l (k * b)| ≤ M) (r : ℝ) :
  r ∈ Set.Icc a b →
    |u r - A * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤ M + m * (b - a) ^ 2 / 2
```

Hypotheses:

- `hT : PhyslibColdAtoms.Scattering.TailWave U l k a u p`
- `hk : 0 < k`
- `ha : 0 < a`
- `hab : a ≤ b`
- `hb : (k * b) ^ 2 ≤ ↑l * (↑l + 1)`
- `hM : 0 ≤ M`
- `hm : 0 ≤ m`
- `hU : ∀ x ∈ Set.Ioo a b, |U x * u x| ≤ m`
- `h1 : |u a - A * PhyslibColdAtoms.Scattering.freeS l (k * a)| ≤ M`
- `h2 : |u b - A * PhyslibColdAtoms.Scattering.freeS l (k * b)| ≤ M`
- `r ∈ Set.Icc a b`

## C. The size of the wave

### `PhyslibColdAtoms.Scattering.HighWave.abs_le_of_sq`

`(3σ)² ≥ 8σ²` and the like: a bound on squares as a bound on the function.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.abs_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
  |x| ≤ y
```

Hypotheses:

- `hy : 0 ≤ y`
- `h : x ^ 2 ≤ y ^ 2`

### `PhyslibColdAtoms.Scattering.HighWave.abs_free_le`

Beyond the turning point the free waves are at most `2σ`.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.abs_free_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {x : ℝ} (hx : σ ^ 2 ≤ x) :
  |PhyslibColdAtoms.Scattering.freeS l x| ≤ 2 * σ ∧ |PhyslibColdAtoms.Scattering.freeC l x| ≤ 2 * σ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hx : σ ^ 2 ≤ x`

### `PhyslibColdAtoms.Scattering.HighWave.one_le_σ`

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.one_le_σ {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) : 1 ≤ σ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`

### `PhyslibColdAtoms.Scattering.HighWave.abs_freeS_le`

`|ŝ_l| ≤ 2σ` everywhere.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.abs_freeS_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {x : ℝ} (hx : 0 < x) :
  |PhyslibColdAtoms.Scattering.freeS l x| ≤ 2 * σ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hx : 0 < x`

### `PhyslibColdAtoms.Scattering.HighWave.sq_value_le`

The amplitude `A² + B²`.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.sq_value_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {r : ℝ} (hr : σ ^ 2 / k ≤ r) :
  u r ^ 2 ≤
      4 * σ ^ 2 *
        (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
          PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2) ∧
    (PhyslibColdAtoms.Scattering.sFactor l k u p r * PhyslibColdAtoms.Scattering.freeC l (k * r) -
          PhyslibColdAtoms.Scattering.cFactor l k u p r *
            PhyslibColdAtoms.Scattering.freeS l (k * r)) ^
        2 ≤
      4 * σ ^ 2 *
        (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
          PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hr : σ ^ 2 / k ≤ r`

### `PhyslibColdAtoms.Scattering.HighWave.hasDerivAt_pow_five`

An integral of `1/r⁶`.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.hasDerivAt_pow_five (C : ℝ) {r : ℝ} (hr : r ≠ 0) :
  HasDerivAt (fun r => -(C / 5 / r ^ 5)) (C / r ^ 6) r
```

Hypotheses:

- `hr : r ≠ 0`

### `PhyslibColdAtoms.Scattering.HighWave.amplitude_slope_le`

The slope of the amplitude `A² + B²` beyond the turning point.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.amplitude_slope_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ}
  {u p : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {r : ℝ}
  (hr : σ ^ 2 / k ≤ r) :
  |2 * (U r * u r) *
          (PhyslibColdAtoms.Scattering.sFactor l k u p r *
              PhyslibColdAtoms.Scattering.freeC l (k * r) -
            PhyslibColdAtoms.Scattering.cFactor l k u p r *
              PhyslibColdAtoms.Scattering.freeS l (k * r)) /
        k| ≤
    8 * D * σ ^ 2 *
          (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
            PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2) /
        k /
      r ^ 6
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hr : σ ^ 2 / k ≤ r`

### `PhyslibColdAtoms.Scattering.HighWave.abs_sub_le_of_pow_six`

The change of a function whose slope is at most `C/r⁶`.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.abs_sub_le_of_pow_six {f f' : ℝ → ℝ} {a b C : ℝ} (ha : 0 < a)
  (hab : a ≤ b) (hC : 0 ≤ C) (hf : AbsolutelyContinuousOnInterval f a b)
  (hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ C / r ^ 6) :
  |f b - f a| ≤ C / 5 / a ^ 5
```

Hypotheses:

- `ha : 0 < a`
- `hab : a ≤ b`
- `hC : 0 ≤ C`
- `hf : AbsolutelyContinuousOnInterval f a b`
- `hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ C / r ^ 6`

### `PhyslibColdAtoms.Scattering.HighWave.amplitude_change_le`

The change of the amplitude beyond the turning point, in terms of its largest value.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.amplitude_change_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ}
  {u p : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {x y M : ℝ}
  (hx : σ ^ 2 / k ≤ x) (hxy : x ≤ y)
  (hM :
    ∀ r ∈ Set.Icc x y,
      PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
          PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2 ≤
        M) :
  |PhyslibColdAtoms.Scattering.sFactor l k u p y * PhyslibColdAtoms.Scattering.sFactor l k u p y +
          PhyslibColdAtoms.Scattering.cFactor l k u p y *
            PhyslibColdAtoms.Scattering.cFactor l k u p y -
        (PhyslibColdAtoms.Scattering.sFactor l k u p x *
            PhyslibColdAtoms.Scattering.sFactor l k u p x +
          PhyslibColdAtoms.Scattering.cFactor l k u p x *
            PhyslibColdAtoms.Scattering.cFactor l k u p x)| ≤
    M / 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hx : σ ^ 2 / k ≤ x`
- `hxy : x ≤ y`
- `hM : ∀ r ∈ Set.Icc x y, PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 + PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2 ≤ M`

### `PhyslibColdAtoms.Scattering.HighWave.factors_le`

**Beyond the turning point the amplitude is nearly constant.**

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.factors_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {a b : ℝ} (ha : σ ^ 2 / k ≤ a)
  (hb : σ ^ 2 / k ≤ b) :
  PhyslibColdAtoms.Scattering.sFactor l k u p a ^ 2 +
      PhyslibColdAtoms.Scattering.cFactor l k u p a ^ 2 ≤
    2 *
      (PhyslibColdAtoms.Scattering.sFactor l k u p b ^ 2 +
        PhyslibColdAtoms.Scattering.cFactor l k u p b ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `ha : σ ^ 2 / k ≤ a`
- `hb : σ ^ 2 / k ≤ b`

## D. In terms of the amplitude far away

### `PhyslibColdAtoms.Scattering.HighWave.amplitude_le`

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.amplitude_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn2 : n ^ 2 = A ^ 2 + B ^ 2) {r : ℝ} (hr : σ ^ 2 / k ≤ r) :
  PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
      PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2 ≤
    2 * n ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`
- `hr : σ ^ 2 / k ≤ r`

### `PhyslibColdAtoms.Scattering.HighWave.far_pos`

The amplitude far away is not zero.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.far_pos {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2) : 0 < n
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn : 0 ≤ n`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`

### `PhyslibColdAtoms.Scattering.HighWave.value_le`

**The wave is nowhere larger than `3σ` times its amplitude far away.**

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.value_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2) {r : ℝ} (hr : c < r) : |u r| ≤ 3 * σ * n
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn : 0 ≤ n`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`
- `hr : c < r`

### `PhyslibColdAtoms.Scattering.HighWave.value_le_pow`

Below half the turning point the wave is smaller by `(r/r_h)¹⁰`.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.value_le_pow {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2) {r : ℝ} (hr : r ∈ Set.Ioc c (σ ^ 2 / (2 * k))) :
  0 < u r ∧ u r ≤ (r / (σ ^ 2 / (2 * k))) ^ 10 * (3 * σ * n)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn : 0 ≤ n`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`
- `hr : r ∈ Set.Ioc c (σ ^ 2 / (2 * k))`

### `PhyslibColdAtoms.Scattering.HighWave.force_le`

The potential times the wave: at most its value at half the turning point, and falling beyond.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.force_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2) {r : ℝ} (hr : c < r) :
  |U r * u r| ≤ D / (σ ^ 2 / (2 * k)) ^ 6 * (3 * σ * n) ∧ |U r * u r| ≤ D / r ^ 6 * (3 * σ * n)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn : 0 ≤ n`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`
- `hr : c < r`

### `PhyslibColdAtoms.Scattering.HighWave.factor_change_le`

**The change of the factors**: at most `384 D k⁴ n/σ⁸`, for the factor of `ĉ_l` anywhere, for the
factor of `ŝ_l` beyond the turning point.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.factor_change_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ}
  {u p : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2) {a b : ℝ} (hab : a ≤ b) :
  (c < a →
      |PhyslibColdAtoms.Scattering.cFactor l k u p b -
            PhyslibColdAtoms.Scattering.cFactor l k u p a| ≤
        384 * D * k ^ 4 * n / σ ^ 8) ∧
    (σ ^ 2 / k ≤ a →
      |PhyslibColdAtoms.Scattering.sFactor l k u p b -
            PhyslibColdAtoms.Scattering.sFactor l k u p a| ≤
        384 * D * k ^ 4 * n / σ ^ 8)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn : 0 ≤ n`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.HighWave.abs_sub_free_le`

**The distance to the free wave.** From a radius `r₁` on, where `ŝ_l` and its slope are at most
`ε`, the wave differs from `A ŝ_l(kr)` by at most the bound here, which falls as `σ⁻⁷` when `ε` does,
and `B ŝ_l(kr)` is as small. Here `A` and `B` are the factors far away.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.abs_sub_free_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ}
  {u p : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {A B n : ℝ}
  (hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A))
  (hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B))
  (hn : 0 ≤ n) (hn2 : n ^ 2 = A ^ 2 + B ^ 2) {r₁ ε v β : ℝ} (hr₁ : c < r₁)
  (h2r : 2 * r₁ ≤ σ ^ 2 / (2 * k)) (hε : 0 ≤ ε)
  (e0 : |PhyslibColdAtoms.Scattering.freeS l (k * r₁)| ≤ ε)
  (e1 : |PhyslibColdAtoms.Scattering.freeS' l (k * r₁)| ≤ ε)
  (hv : v = (2 * r₁ / (σ ^ 2 / (2 * k))) ^ 10 * (3 * σ * n)) (hβ : β = v * ε * (1 / (k * r₁) + 1))
  {r : ℝ} (hr : r₁ ≤ r) :
  |u r - A * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤
      v + n * ε + 2 * σ * (3 * (384 * D * k ^ 4 * n / σ ^ 8) + β) ∧
    |B * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤
      v + n * ε + 2 * σ * (3 * (384 * D * k ^ 4 * n / σ ^ 8) + β)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hA : Filter.Tendsto (PhyslibColdAtoms.Scattering.sFactor l k u p) Filter.atTop (nhds A)`
- `hB : Filter.Tendsto (PhyslibColdAtoms.Scattering.cFactor l k u p) Filter.atTop (nhds B)`
- `hn : 0 ≤ n`
- `hn2 : n ^ 2 = A ^ 2 + B ^ 2`
- `hr₁ : c < r₁`
- `h2r : 2 * r₁ ≤ σ ^ 2 / (2 * k)`
- `hε : 0 ≤ ε`
- `e0 : |PhyslibColdAtoms.Scattering.freeS l (k * r₁)| ≤ ε`
- `e1 : |PhyslibColdAtoms.Scattering.freeS' l (k * r₁)| ≤ ε`
- `hv : v = (2 * r₁ / (σ ^ 2 / (2 * k))) ^ 10 * (3 * σ * n)`
- `hβ : β = v * ε * (1 / (k * r₁) + 1)`
- `hr : r₁ ≤ r`
