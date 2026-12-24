# Waves of large angular momentum

Module `PhyslibColdAtoms.Scattering.HighWaves`, source [`PhyslibColdAtoms/Scattering/HighWaves.lean`](../../../PhyslibColdAtoms/Scattering/HighWaves.lean).

## Overview

For large `l` the centrifugal barrier `l(l+1)/r²` keeps a partial wave away from the potential,
whatever the lower waves do. With `σ⁴ = l(l+1)` the turning point is at `r = σ²/k`. Up to half of it
the wave grows at least as `r¹⁰`, and up to the turning point it still rises. Its size beyond is
the subject of `HighWaveSizes`.

## Key results

* `abs_le_of_max_principle` : `f'' = qf + g` with `q ≥ 0` is bounded by its values at the ends and
  by `g`.
* `HighWave.grows`, `HighWave.slope_le`, `HighWave.rises` : the growth of the wave.

## A. Functions with a derivative almost everywhere

### `PhyslibColdAtoms.Scattering.le_of_ac`

An absolutely continuous function with a slope `≥ 0` almost everywhere does not fall.

```lean
theorem PhyslibColdAtoms.Scattering.le_of_ac {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (hf : AbsolutelyContinuousOnInterval f a b)
  (hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ 0 ≤ f' r) : f a ≤ f b
```

Hypotheses:

- `hab : a ≤ b`
- `hf : AbsolutelyContinuousOnInterval f a b`
- `hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ 0 ≤ f' r`

### `PhyslibColdAtoms.Scattering.abs_sub_le_of_ac`

A bound on the change from a bound on the slope.

```lean
theorem PhyslibColdAtoms.Scattering.abs_sub_le_of_ac {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (hf : AbsolutelyContinuousOnInterval f a b) (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
  (hg' : ContinuousOn g' (Set.uIcc a b))
  (hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ g' r) :
  |f b - f a| ≤ g b - g a
```

Hypotheses:

- `hab : a ≤ b`
- `hf : AbsolutelyContinuousOnInterval f a b`
- `hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x`
- `hg' : ContinuousOn g' (Set.uIcc a b)`
- `hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f (f' r) r ∧ |f' r| ≤ g' r`

### `PhyslibColdAtoms.Scattering.nonpos_of_convex_where_pos`

A function that is convex wherever it is positive, and not positive at the ends, is not positive
between them.

```lean
theorem PhyslibColdAtoms.Scattering.nonpos_of_convex_where_pos {F F' F'' : ℝ → ℝ} {a b : ℝ}
  (hF : ∀ r ∈ Set.Icc a b, HasDerivAt F (F' r) r)
  (hF' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, AbsolutelyContinuousOnInterval F' x y)
  (hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → 0 < F r → HasDerivAt F' (F'' r) r ∧ 0 ≤ F'' r) (ha : F a ≤ 0)
  (hb : F b ≤ 0) (r : ℝ) : r ∈ Set.Icc a b → F r ≤ 0
```

Hypotheses:

- `hF : ∀ r ∈ Set.Icc a b, HasDerivAt F (F' r) r`
- `hF' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, AbsolutelyContinuousOnInterval F' x y`
- `hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → 0 < F r → HasDerivAt F' (F'' r) r ∧ 0 ≤ F'' r`
- `ha : F a ≤ 0`
- `hb : F b ≤ 0`
- `r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.abs_le_of_max_principle`

**A maximum principle**: `f'' = qf + g` with `q ≥ 0` and `|g| ≤ m` gives
`|f| ≤ M + m(b-a)²/2` on `[a, b]`, if `|f| ≤ M` at the two ends.

```lean
theorem PhyslibColdAtoms.Scattering.abs_le_of_max_principle {f f' q g : ℝ → ℝ} {a b M m : ℝ} (hM : 0 ≤ M)
  (hm : 0 ≤ m) (hf : ∀ r ∈ Set.Icc a b, HasDerivAt f (f' r) r)
  (hf' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, AbsolutelyContinuousOnInterval f' x y)
  (hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f' (q r * f r + g r) r)
  (hq : ∀ r ∈ Set.Ioo a b, 0 ≤ q r) (hg : ∀ r ∈ Set.Ioo a b, |g r| ≤ m) (ha : |f a| ≤ M)
  (hb : |f b| ≤ M) (r : ℝ) : r ∈ Set.Icc a b → |f r| ≤ M + m * (b - a) ^ 2 / 2
```

Hypotheses:

- `hM : 0 ≤ M`
- `hm : 0 ≤ m`
- `hf : ∀ r ∈ Set.Icc a b, HasDerivAt f (f' r) r`
- `hf' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, AbsolutelyContinuousOnInterval f' x y`
- `hd : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt f' (q r * f r + g r) r`
- `hq : ∀ r ∈ Set.Ioo a b, 0 ≤ q r`
- `hg : ∀ r ∈ Set.Ioo a b, |g r| ≤ m`
- `ha : |f a| ≤ M`
- `hb : |f b| ≤ M`
- `r ∈ Set.Icc a b`

## B. The wave below the turning point

### `PhyslibColdAtoms.Scattering.HighWave`

A partial wave whose `l` is large enough for the potential: `σ⁴ = l(l+1)`, the turning point is
`σ²/k`, and `u` starts from the core (or from the centre) like a growing wave.

```lean
structure PhyslibColdAtoms.Scattering.HighWave (U : ℝ → ℝ) (l : ℕ) (k c D B₀ σ : ℝ) (u p : ℝ → ℝ) : Prop
```

Definition:

```lean
structure HighWave (U : ℝ → ℝ) (l : ℕ) (k c D B₀ σ : ℝ) (u p : ℝ → ℝ) : Prop where
  tail : ∀ ρ, c < ρ → TailWave U l k ρ u p
  start : ∀ᶠ r in 𝓝[>] c, 0 < u r ∧ 10 * u r ≤ r * p r
  c_nonneg : 0 ≤ c
  k_pos : 0 < k
  σ_pos : 0 < σ
  one_le : 1 ≤ l
  hσ : (σ ^ 2) ^ 2 = l * (l + 1)
  tail_le : ∀ r, c < r → |U r| ≤ D / r ^ 6
  low : ∀ r, c < r → r ^ 2 * |U r| ≤ B₀
  large : 90 + B₀ ≤ 3 / 4 * (l * (l + 1))
  large' : 64 * D * k ^ 4 ≤ (σ ^ 2) ^ 4
  core_lt : c < σ ^ 2 / (2 * k)
```

### `PhyslibColdAtoms.Scattering.HighWave.D_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.D_nonneg {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) : 0 ≤ D
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`

### `PhyslibColdAtoms.Scattering.HighWave.half_pos`

Half the turning point.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.half_pos {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) : 0 < σ ^ 2 / (2 * k)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`

### `PhyslibColdAtoms.Scattering.HighWave.turn_eq`

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.turn_eq {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) : σ ^ 2 / k = 2 * (σ ^ 2 / (2 * k))
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`

### `PhyslibColdAtoms.Scattering.HighWave.half_le_turn`

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.half_le_turn {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) : σ ^ 2 / (2 * k) ≤ σ ^ 2 / k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`

### `PhyslibColdAtoms.Scattering.HighWave.grows`

**Growth**: `r u' ≥ 10 u` up to half the turning point.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.grows {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {r : ℝ}
  (hr : r ∈ Set.Ioc c (σ ^ 2 / (2 * k))) : 0 < u r ∧ 10 * u r ≤ r * p r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hr : r ∈ Set.Ioc c (σ ^ 2 / (2 * k))`

### `PhyslibColdAtoms.Scattering.HighWave.slope_mono`

Up to half the turning point the slope rises.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.slope_mono {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {a b : ℝ} (ha : c < a) (hab : a ≤ b)
  (hb : b ≤ σ ^ 2 / (2 * k)) : p a ≤ p b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `ha : c < a`
- `hab : a ≤ b`
- `hb : b ≤ σ ^ 2 / (2 * k)`

### `PhyslibColdAtoms.Scattering.HighWave.slope_le`

The slope is bounded by the wave a little further out.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.slope_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {r : ℝ} (hr : c < r)
  (h2 : 2 * r ≤ σ ^ 2 / (2 * k)) : 0 < p r ∧ p r ≤ u (2 * r) / r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hr : c < r`
- `h2 : 2 * r ≤ σ ^ 2 / (2 * k)`

### `PhyslibColdAtoms.Scattering.HighWave.sq_mul_le`

Between half the turning point and the turning point the potential is weak.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.sq_mul_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {r : ℝ} (hr : σ ^ 2 / (2 * k) ≤ r) :
  r ^ 2 * |U r| ≤ 1 / 4
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hr : σ ^ 2 / (2 * k) ≤ r`

### `PhyslibColdAtoms.Scattering.HighWave.rises`

**Up to the turning point the wave rises.**

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.rises {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {r : ℝ}
  (hr : r ∈ Set.Ioc c (σ ^ 2 / k)) : 0 < u r ∧ 0 ≤ p r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hr : r ∈ Set.Ioc c (σ ^ 2 / k)`
