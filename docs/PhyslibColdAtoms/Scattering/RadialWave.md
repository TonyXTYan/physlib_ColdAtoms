# The radial equation `u'' = W u`

Module `PhyslibColdAtoms.Scattering.RadialWave`, source [`PhyslibColdAtoms/Scattering/RadialWave.lean`](../../../PhyslibColdAtoms/Scattering/RadialWave.lean).

## Overview

For two atoms with no relative angular momentum the relative wave is `ψ = u(r)/r`, and `u` obeys
`u'' = W u` with `W = mV/ħ² - k²`. A square well has a jump, so the equation is used in integrated
form: `u' = p` and `p(b) - p(a) = ∫ₐᵇ W u`, for a measurable and bounded `W`. Where `W` is
continuous this is the usual equation.

## Key results

* `IsRadialWave` : the equation for a wave `u` with slope `p`; `IsRadialWave.hasDerivAt_slope`
  recovers `u'' = W u` where `W` is continuous.
* `isRadialWave_wave` : **existence**. The series `wave W c` of repeated integrals solves the
  equation, vanishes at `c` and has slope `1` there.
* `IsRadialWave.eqOn_of_initial`, `IsRadialWave.unique` : **uniqueness**. Value and slope at one
  point fix the wave.
* `abs_wave_sub_wave_le` : the wave depends continuously on `W`, with an explicit bound.
* `le_wave`, `one_le_waveSlope` : if `W ≥ 0` the wave is at least `r - c` and its slope
  at least `1`.

## A. The equation

### `PhyslibColdAtoms.Scattering.BoundedBy`

`W` is measurable and `|W| ≤ M`.

```lean
structure PhyslibColdAtoms.Scattering.BoundedBy (W : ℝ → ℝ) (M : ℝ) : Prop
```

Definition:

```lean
structure BoundedBy (W : ℝ → ℝ) (M : ℝ) : Prop where
  meas : Measurable W
  abs_le : ∀ r, |W r| ≤ M
```

### `PhyslibColdAtoms.Scattering.BoundedBy.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedBy.nonneg {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) : 0 ≤ M
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.BoundedBy.intervalIntegrable_mul`

```lean
theorem PhyslibColdAtoms.Scattering.BoundedBy.intervalIntegrable_mul {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
  IntervalIntegrable (fun s => W s * f s) MeasureTheory.volume a b
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.boundedBy_const`

```lean
theorem PhyslibColdAtoms.Scattering.boundedBy_const (κ : ℝ) :
  PhyslibColdAtoms.Scattering.BoundedBy (fun x => κ) |κ|
```

### `PhyslibColdAtoms.Scattering.IsRadialWave`

`u` has slope `p`, and the slope changes by `∫ W u`: the equation `u'' = W u` in integrated
form.

```lean
structure PhyslibColdAtoms.Scattering.IsRadialWave (W u p : ℝ → ℝ) : Prop
```

Definition:

```lean
structure IsRadialWave (W u p : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ r, HasDerivAt u (p r) r
  slope_sub : ∀ a b, p b - p a = ∫ s in a..b, W s * u s
```

### `PhyslibColdAtoms.Scattering.IsRadialWave.continuous`

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.continuous {W u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p) : Continuous u
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`

### `PhyslibColdAtoms.Scattering.IsRadialWave.slope_eq`

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.slope_eq {W u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p) (a r : ℝ) :
  p r = p a + ∫ (s : ℝ) in a..r, W s * u s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`

### `PhyslibColdAtoms.Scattering.IsRadialWave.continuous_slope`

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.continuous_slope {W : ℝ → ℝ} {M : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) : Continuous p
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.IsRadialWave.eq_add_integral`

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.eq_add_integral {W : ℝ → ℝ} {M : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (a r : ℝ) : u r = u a + ∫ (s : ℝ) in a..r, p s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.IsRadialWave.hasDerivAt_slope`

Where `W` is continuous, `u'' = W u` in the usual sense.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.hasDerivAt_slope {W : ℝ → ℝ} {M : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {r : ℝ} (hr : ContinuousAt W r) :
  HasDerivAt p (W r * u r) r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hr : ContinuousAt W r`

### `PhyslibColdAtoms.Scattering.IsRadialWave.linear`

Sums of waves are waves.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.linear {W : ℝ → ℝ} {M : ℝ} {u p v q : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (h' : PhyslibColdAtoms.Scattering.IsRadialWave W v q)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (a b : ℝ) :
  PhyslibColdAtoms.Scattering.IsRadialWave W (fun r => a * u r + b * v r) fun r => a * p r + b * q r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `h' : PhyslibColdAtoms.Scattering.IsRadialWave W v q`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.IsRadialWave.reflect`

The mirror image of a wave.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.reflect {W u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p) :
  PhyslibColdAtoms.Scattering.IsRadialWave (fun r => W (-r)) (fun r => u (-r)) fun r => -p (-r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`

## B. Growth and uniqueness

### `PhyslibColdAtoms.Scattering.le_mul_exp_of_le_integral`

Grönwall's inequality in integral form.

```lean
theorem PhyslibColdAtoms.Scattering.le_mul_exp_of_le_integral {f : ℝ → ℝ} (hf : Continuous f) {A K a b : ℝ}
  (hK : 0 ≤ K) (h : ∀ r ∈ Set.Icc a b, f r ≤ A + K * ∫ (s : ℝ) in a..r, f s) {r : ℝ}
  (hr : r ∈ Set.Icc a b) : f r ≤ A * Real.exp (K * (r - a))
```

Hypotheses:

- `hf : Continuous f`
- `hK : 0 ≤ K`
- `h : ∀ r ∈ Set.Icc a b, f r ≤ A + K * ∫ (s : ℝ) in a..r, f s`
- `hr : r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.abs_add_abs_le`

The estimate behind uniqueness and continuity: if `d' = e` and `e` changes at most by
`∫ (M |d| + ε)`, then `|d| + |e|` stays small.

```lean
theorem PhyslibColdAtoms.Scattering.abs_add_abs_le {d e : ℝ → ℝ} (hd : ∀ (r : ℝ), HasDerivAt d (e r) r)
  (he : Continuous e) {M ε a b : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
  (h : ∀ r ∈ Set.Icc a b, |e r - e a| ≤ ∫ (s : ℝ) in a..r, M * |d s| + ε) {r : ℝ}
  (hr : r ∈ Set.Icc a b) :
  |d r| + |e r| ≤ (|d a| + |e a| + ε * (b - a)) * Real.exp ((1 + M) * (r - a))
```

Hypotheses:

- `hd : ∀ (r : ℝ), HasDerivAt d (e r) r`
- `he : Continuous e`
- `hM : 0 ≤ M`
- `hε : 0 ≤ ε`
- `h : ∀ r ∈ Set.Icc a b, |e r - e a| ≤ ∫ (s : ℝ) in a..r, M * |d s| + ε`
- `hr : r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.abs_slope_sub_le`

A bound on the change of the slope of the difference of two waves.

```lean
theorem PhyslibColdAtoms.Scattering.abs_slope_sub_le {W₁ W₂ : ℝ → ℝ} {M₁ M₂ : ℝ} {u p v q : ℝ → ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W₁ u p)
  (h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W₂ v q)
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M₁)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M₂) {a b ε : ℝ}
  (hε : ∀ s ∈ Set.Ioc a b, |W₁ s - W₂ s| * |v s| ≤ ε) {r : ℝ} (hr : r ∈ Set.Icc a b) :
  |p r - q r - (p a - q a)| ≤ ∫ (s : ℝ) in a..r, M₁ * |u s - v s| + ε
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W₁ u p`
- `h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W₂ v q`
- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M₁`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M₂`
- `hε : ∀ s ∈ Set.Ioc a b, |W₁ s - W₂ s| * |v s| ≤ ε`
- `hr : r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.IsRadialWave.eqOn_of_initial`

**Uniqueness, forwards.** Two waves with the same value and slope at `a`, for equations that
agree between `a` and `b`, are the same between `a` and `b`.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.eqOn_of_initial {W₁ W₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
  {u p v q : ℝ → ℝ} (h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W₁ u p)
  (h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W₂ v q)
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M₁)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M₂) {a b : ℝ}
  (hW : ∀ s ∈ Set.Ioc a b, W₁ s = W₂ s) (hu : u a = v a) (hp : p a = q a) {r : ℝ}
  (hr : r ∈ Set.Icc a b) : u r = v r ∧ p r = q r
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W₁ u p`
- `h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W₂ v q`
- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M₁`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M₂`
- `hW : ∀ s ∈ Set.Ioc a b, W₁ s = W₂ s`
- `hu : u a = v a`
- `hp : p a = q a`
- `hr : r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.IsRadialWave.unique`

**Uniqueness.** Value and slope at one point fix a wave everywhere.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.unique {W : ℝ → ℝ} {M : ℝ} {u p v q : ℝ → ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W v q)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {a : ℝ} (hu : u a = v a) (hp : p a = q a)
  (r : ℝ) : u r = v r ∧ p r = q r
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W v q`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hu : u a = v a`
- `hp : p a = q a`

### `PhyslibColdAtoms.Scattering.IsRadialWave.ne_zero_of_ne_zero`

A wave that is not zero everywhere never has value and slope zero at the same point.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.ne_zero_of_ne_zero {W : ℝ → ℝ} {M : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {a : ℝ} (ha : u a ≠ 0 ∨ p a ≠ 0) (r : ℝ) :
  u r ≠ 0 ∨ p r ≠ 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `ha : u a ≠ 0 ∨ p a ≠ 0`

## C. Existence

### `PhyslibColdAtoms.Scattering.slopeTerm`

Terms of the slope: `1`, then `∫ W uₙ`, where `uₙ` is the primitive of the term before.

```lean
def PhyslibColdAtoms.Scattering.slopeTerm (W : ℝ → ℝ) (c : ℝ) : ℕ → ℝ → ℝ
```

Definition:

```lean
noncomputable def slopeTerm (W : ℝ → ℝ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun r => ∫ s in c..r, W s * ∫ t in c..s, slopeTerm W c n t
```

### `PhyslibColdAtoms.Scattering.waveTerm`

Terms of the wave: `r - c`, then repeated integrals of `W uₙ`.

```lean
def PhyslibColdAtoms.Scattering.waveTerm (W : ℝ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def waveTerm (W : ℝ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in c..r, slopeTerm W c n t
```

### `PhyslibColdAtoms.Scattering.wave`

The wave that vanishes at `c` with slope `1`.

```lean
def PhyslibColdAtoms.Scattering.wave (W : ℝ → ℝ) (c r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def wave (W : ℝ → ℝ) (c r : ℝ) : ℝ := ∑' n, waveTerm W c n r
```

### `PhyslibColdAtoms.Scattering.waveSlope`

The slope of `wave`.

```lean
def PhyslibColdAtoms.Scattering.waveSlope (W : ℝ → ℝ) (c r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def waveSlope (W : ℝ → ℝ) (c r : ℝ) : ℝ := ∑' n, slopeTerm W c n r
```

### `PhyslibColdAtoms.Scattering.slopeTerm_succ`

```lean
theorem PhyslibColdAtoms.Scattering.slopeTerm_succ (W : ℝ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) :
  PhyslibColdAtoms.Scattering.slopeTerm W c (n + 1) r =
    ∫ (s : ℝ) in c..r, W s * PhyslibColdAtoms.Scattering.waveTerm W c n s
```

### `PhyslibColdAtoms.Scattering.continuous_slopeTerm`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_slopeTerm {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) (n : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.slopeTerm W c n)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.continuous_waveTerm`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_waveTerm {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) (n : ℕ) :
  Continuous (PhyslibColdAtoms.Scattering.waveTerm W c n)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.abs_integral_le_pow`

`|∫_c^r f| ≤ C |r - c|^{k+1}/(k+1)` when `|f| ≤ C |s - c|^k`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_integral_le_pow {f : ℝ → ℝ} {C c : ℝ} {k : ℕ}
  (h : ∀ (s : ℝ), |f s| ≤ C * |s - c| ^ k) (r : ℝ) :
  |∫ (s : ℝ) in c..r, f s| ≤ C * (|r - c| ^ (k + 1) / (↑k + 1))
```

Hypotheses:

- `h : ∀ (s : ℝ), |f s| ≤ C * |s - c| ^ k`

### `PhyslibColdAtoms.Scattering.abs_slopeTerm_le_and`

```lean
theorem PhyslibColdAtoms.Scattering.abs_slopeTerm_le_and {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) (n : ℕ) :
  (∀ (r : ℝ),
      |PhyslibColdAtoms.Scattering.slopeTerm W c n r| ≤ M ^ n / ↑n.factorial * |r - c| ^ (2 * n)) ∧
    ∀ (r : ℝ),
      |PhyslibColdAtoms.Scattering.waveTerm W c n r| ≤ M ^ n / ↑n.factorial * |r - c| ^ (2 * n + 1)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.summable_bound`

Bounds of the terms that hold on `|s - c| ≤ L`, and their sum.

```lean
theorem PhyslibColdAtoms.Scattering.summable_bound (M L C : ℝ) :
  Summable fun n => C * ((M * L ^ 2) ^ n / ↑n.factorial)
```

### `PhyslibColdAtoms.Scattering.abs_slopeTerm_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_slopeTerm_le {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c L s : ℝ} (hs : |s - c| ≤ L) (n : ℕ) :
  |PhyslibColdAtoms.Scattering.slopeTerm W c n s| ≤ 1 * ((M * L ^ 2) ^ n / ↑n.factorial)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hs : |s - c| ≤ L`

### `PhyslibColdAtoms.Scattering.abs_waveTerm_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_waveTerm_le {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c L s : ℝ} (hs : |s - c| ≤ L) (n : ℕ) :
  |PhyslibColdAtoms.Scattering.waveTerm W c n s| ≤ L * ((M * L ^ 2) ^ n / ↑n.factorial)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hs : |s - c| ≤ L`

### `PhyslibColdAtoms.Scattering.hasSum_slopeTerm`

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_slopeTerm {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c r : ℝ) :
  HasSum (fun n => PhyslibColdAtoms.Scattering.slopeTerm W c n r)
    (PhyslibColdAtoms.Scattering.waveSlope W c r)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.hasSum_waveTerm`

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_waveTerm {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c r : ℝ) :
  HasSum (fun n => PhyslibColdAtoms.Scattering.waveTerm W c n r)
    (PhyslibColdAtoms.Scattering.wave W c r)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.abs_sub_le_of_mem_uIoc`

```lean
theorem PhyslibColdAtoms.Scattering.abs_sub_le_of_mem_uIoc {c r s : ℝ} (h : s ∈ Set.uIoc c r) :
  |s - c| ≤ |r - c|
```

Hypotheses:

- `h : s ∈ Set.uIoc c r`

### `PhyslibColdAtoms.Scattering.continuous_waveSlope`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_waveSlope {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.waveSlope W c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.wave_eq_integral`

```lean
theorem PhyslibColdAtoms.Scattering.wave_eq_integral {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c r : ℝ) :
  PhyslibColdAtoms.Scattering.wave W c r =
    ∫ (s : ℝ) in c..r, PhyslibColdAtoms.Scattering.waveSlope W c s
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.hasDerivAt_wave`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_wave {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c r : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.wave W c) (PhyslibColdAtoms.Scattering.waveSlope W c r) r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.continuous_wave`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_wave {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.wave W c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.waveSlope_eq_integral`

```lean
theorem PhyslibColdAtoms.Scattering.waveSlope_eq_integral {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c r : ℝ) :
  PhyslibColdAtoms.Scattering.waveSlope W c r =
    1 + ∫ (s : ℝ) in c..r, W s * PhyslibColdAtoms.Scattering.wave W c s
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.isRadialWave_wave`

**Existence.** For every bounded measurable `W`, `wave W c` solves `u'' = W u`.

```lean
theorem PhyslibColdAtoms.Scattering.isRadialWave_wave {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) :
  PhyslibColdAtoms.Scattering.IsRadialWave W (PhyslibColdAtoms.Scattering.wave W c)
    (PhyslibColdAtoms.Scattering.waveSlope W c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.wave_self`

```lean
theorem PhyslibColdAtoms.Scattering.wave_self (W : ℝ → ℝ) (c : ℝ) :
  PhyslibColdAtoms.Scattering.wave W c c = 0
```

### `PhyslibColdAtoms.Scattering.waveSlope_self`

```lean
theorem PhyslibColdAtoms.Scattering.waveSlope_self {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (c : ℝ) :
  PhyslibColdAtoms.Scattering.waveSlope W c c = 1
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`

### `PhyslibColdAtoms.Scattering.IsRadialWave.eq_mul_wave`

Every wave that vanishes at `c` is a multiple of `wave W c`.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.eq_mul_wave {W : ℝ → ℝ} {M : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c : ℝ} (hc : u c = 0) (r : ℝ) :
  u r = p c * PhyslibColdAtoms.Scattering.wave W c r ∧
    p r = p c * PhyslibColdAtoms.Scattering.waveSlope W c r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : u c = 0`

### `PhyslibColdAtoms.Scattering.abs_wave_add_le`

Growth: `|u| + |u'| ≤ e^{(1+M)(r-c)}`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_wave_add_le {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c r : ℝ} (hr : c ≤ r) :
  |PhyslibColdAtoms.Scattering.wave W c r| + |PhyslibColdAtoms.Scattering.waveSlope W c r| ≤
    Real.exp ((1 + M) * (r - c))
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hr : c ≤ r`

### `PhyslibColdAtoms.Scattering.abs_wave_sub_wave_le`

**The wave depends continuously on the potential.** If `|W₁ - W₂| ≤ η`, the waves and their
slopes differ by at most `η (r - c) e^{2(1+M)(r-c)}`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_wave_sub_wave_le {W₁ W₂ : ℝ → ℝ} {M : ℝ}
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M) {η : ℝ} (hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η)
  {c r : ℝ} (hr : c ≤ r) :
  |PhyslibColdAtoms.Scattering.wave W₁ c r - PhyslibColdAtoms.Scattering.wave W₂ c r| +
      |PhyslibColdAtoms.Scattering.waveSlope W₁ c r -
          PhyslibColdAtoms.Scattering.waveSlope W₂ c r| ≤
    η * (r - c) * Real.exp (2 * ((1 + M) * (r - c)))
```

Hypotheses:

- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M`
- `hη : ∀ (s : ℝ), |W₁ s - W₂ s| ≤ η`
- `hr : c ≤ r`

## D. Repulsion

### `PhyslibColdAtoms.Scattering.slopeTerm_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.slopeTerm_nonneg {W : ℝ → ℝ} {c : ℝ} (h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s)
  (n : ℕ) {r : ℝ} (hr : c ≤ r) : 0 ≤ PhyslibColdAtoms.Scattering.slopeTerm W c n r
```

Hypotheses:

- `h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s`
- `hr : c ≤ r`

### `PhyslibColdAtoms.Scattering.one_le_waveSlope`

For `W ≥ 0` the slope never drops below its first value.

```lean
theorem PhyslibColdAtoms.Scattering.one_le_waveSlope {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c : ℝ} (h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s) {r : ℝ}
  (hr : c ≤ r) : 1 ≤ PhyslibColdAtoms.Scattering.waveSlope W c r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s`
- `hr : c ≤ r`

### `PhyslibColdAtoms.Scattering.le_wave`

For `W ≥ 0` the wave lies above the straight line `r - c`.

```lean
theorem PhyslibColdAtoms.Scattering.le_wave {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c : ℝ} (h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s) {r : ℝ}
  (hr : c ≤ r) : r - c ≤ PhyslibColdAtoms.Scattering.wave W c r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s`
- `hr : c ≤ r`

### `PhyslibColdAtoms.Scattering.waveSlope_mono`

For `W ≥ 0` the slope only grows.

```lean
theorem PhyslibColdAtoms.Scattering.waveSlope_mono {W : ℝ → ℝ} {M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {c : ℝ} (h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s)
  {r r' : ℝ} (hr : c ≤ r) (hrr : r ≤ r') :
  PhyslibColdAtoms.Scattering.waveSlope W c r ≤ PhyslibColdAtoms.Scattering.waveSlope W c r'
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `h : ∀ (s : ℝ), c ≤ s → 0 ≤ W s`
- `hr : c ≤ r`
- `hrr : r ≤ r'`

## E. Constant `W`

### `PhyslibColdAtoms.Scattering.isRadialWave_free`

Free motion: `W = -k²` gives sines and cosines.

```lean
theorem PhyslibColdAtoms.Scattering.isRadialWave_free (k R A B : ℝ) :
  PhyslibColdAtoms.Scattering.IsRadialWave (fun x => -k ^ 2)
    (fun r => A * Real.cos (k * (r - R)) + B * Real.sin (k * (r - R))) fun r =>
    k * (B * Real.cos (k * (r - R)) - A * Real.sin (k * (r - R)))
```

### `PhyslibColdAtoms.Scattering.isRadialWave_line`

`W = 0` gives straight lines.

```lean
theorem PhyslibColdAtoms.Scattering.isRadialWave_line (R A B : ℝ) :
  PhyslibColdAtoms.Scattering.IsRadialWave (fun x => 0) (fun r => A + B * (r - R)) fun x => B
```

### `PhyslibColdAtoms.Scattering.isRadialWave_barrier`

A flat barrier: `W = κ²` gives hyperbolic sines.

```lean
theorem PhyslibColdAtoms.Scattering.isRadialWave_barrier (κ B : ℝ) :
  PhyslibColdAtoms.Scattering.IsRadialWave (fun x => κ ^ 2) (fun r => B * Real.sinh (κ * r))
    fun r => κ * (B * Real.cosh (κ * r))
```
