# Scattering by a potential with a long tail

Module `PhyslibColdAtoms.Scattering.LongTail`, source [`PhyslibColdAtoms/Scattering/LongTail.lean`](../../../PhyslibColdAtoms/Scattering/LongTail.lean).

## Overview

`ShortRange` potentials are zero beyond some radius. Two real atoms attract each other at every
distance, with `V ≈ -C₆/r⁶`. Here the potential only has to satisfy `∫ r²|U| dr < ∞` from the core
on, which holds for every tail that falls faster than `1/r³`. The radial wave is written as

`u(r) = 𝒜(r) sin(kr)/k + ℬ(r) cos(kr)`.

Without a tail the two factors would be constant outside; with a tail they change by integrals of
`U u`, which converge.

## Key results

* `integral_mul_radial` : integration by parts for the radial equation.
* `sinFactor_sub`, `cosFactor_sub` : how the two factors change with the distance.
* `exists_factor_bound` : they are bounded, with one bound for all wave numbers up to `κ`.
* `tendsto_u_sub_outer` : **far away the wave is the free one** with the factors `outerSin k` and
  `outerCos k`; `outer_ne_zero` : they never vanish together.
* `scatteringLength`, `tendsto_u_zero_sub` : **the scattering length of a potential with a tail**:
  the zero-energy wave approaches `α(r - a)`.
* `tendsto_cut_scatteringLength` : **cutting the tail off is allowed**: the scattering lengths of the
  cut potentials tend to `a`.
* `tendsto_amplitude`, `tendsto_crossSection` : **`f → -a` and `σ → 4πa²`** at low energy, as for a
  potential of finite range.
* `scatteringLength_ofShortRange` : for a finite range nothing changes.
* `integrable_of_inv_six`, `tail_le_of_inv_six` : a `1/r⁶` tail is allowed, and cutting it at `R`
  changes the factors by at most a constant times `R⁻³`.

## A. Integration by parts

### `PhyslibColdAtoms.Scattering.IsRadialWave.integral_mul_radial`

`∫ₐᵇ f W u = f(b)u'(b) - f(a)u'(a) - ∫ₐᵇ f' u'` for a function `f` with a continuous
derivative.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.integral_mul_radial {W u p : ℝ → ℝ} {M : ℝ}
  (h : PhyslibColdAtoms.Scattering.IsRadialWave W u p)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {f f' : ℝ → ℝ}
  (hf : ∀ (x : ℝ), HasDerivAt f (f' x) x) (hf' : Continuous f') (a b : ℝ) :
  ∫ (s : ℝ) in a..b, f s * (W s * u s) = f b * p b - f a * p a - ∫ (s : ℝ) in a..b, f' s * p s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave W u p`
- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hf : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `hf' : Continuous f'`

### `PhyslibColdAtoms.Scattering.sinOver`

`sin(kr)/k`, and `r` for `k = 0`.

```lean
def PhyslibColdAtoms.Scattering.sinOver (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sinOver (k r : ℝ) : ℝ := r * Real.sinc (k * r)
```

### `PhyslibColdAtoms.Scattering.mul_sinOver`

```lean
theorem PhyslibColdAtoms.Scattering.mul_sinOver (k r : ℝ) :
  k * PhyslibColdAtoms.Scattering.sinOver k r = Real.sin (k * r)
```

### `PhyslibColdAtoms.Scattering.sinOver_zero`

```lean
theorem PhyslibColdAtoms.Scattering.sinOver_zero (r : ℝ) : PhyslibColdAtoms.Scattering.sinOver 0 r = r
```

### `PhyslibColdAtoms.Scattering.sinOver_eq`

```lean
theorem PhyslibColdAtoms.Scattering.sinOver_eq {k : ℝ} (hk : k ≠ 0) (r : ℝ) :
  PhyslibColdAtoms.Scattering.sinOver k r = Real.sin (k * r) / k
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.abs_sinOver_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_sinOver_le (k r : ℝ) :
  |PhyslibColdAtoms.Scattering.sinOver k r| ≤ |r|
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_cos_mul`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_cos_mul (k r : ℝ) :
  HasDerivAt (fun r => Real.cos (k * r)) (-(k * Real.sin (k * r))) r
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_sinOver`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_sinOver (k r : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Scattering.sinOver k) (Real.cos (k * r)) r
```

### `PhyslibColdAtoms.Scattering.continuous_sinOver_left`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_sinOver_left (r : ℝ) :
  Continuous fun k => PhyslibColdAtoms.Scattering.sinOver k r
```

### `PhyslibColdAtoms.Scattering.continuous_sinOver`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_sinOver (k : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.sinOver k)
```

## B. The potential and the two factors

### `PhyslibColdAtoms.Scattering.LongTail`

A potential in the form `U = mV/ħ²` (or `2m_r V/ħ²` for two species): hard for `r < core`,
bounded and measurable from there on, with a tail for which `∫ r²|U| dr` is finite.

```lean
structure PhyslibColdAtoms.Scattering.LongTail : Type
```

Definition:

```lean
structure LongTail where
  /-- The potential times `m/ħ²`. -/
  U : ℝ → ℝ
  /-- Radius of the hard core; `0` for no core. -/
  core : ℝ
  /-- A bound on `|U|`. -/
  bound : ℝ
  core_nonneg : 0 ≤ core
  boundedBy : BoundedBy U bound
  integrable : IntegrableOn (fun r => r ^ 2 * |U r|) (Ioi core)
```

### `PhyslibColdAtoms.Scattering.LongTail.coeff`

The coefficient `U - k²` of the radial equation.

```lean
def PhyslibColdAtoms.Scattering.LongTail.coeff (L : PhyslibColdAtoms.Scattering.LongTail) (k r : ℝ) : ℝ
```

Definition:

```lean
def coeff (k r : ℝ) : ℝ := L.U r - k ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.coeff_boundedBy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.coeff_boundedBy (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : PhyslibColdAtoms.Scattering.BoundedBy (L.coeff k) (L.bound + k ^ 2)
```

### `PhyslibColdAtoms.Scattering.LongTail.u`

The radial wave at wave number `k`: zero at the core, with slope `1` there.

```lean
def PhyslibColdAtoms.Scattering.LongTail.u (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) : ℝ → ℝ
```

Definition:

```lean
noncomputable def u (k : ℝ) : ℝ → ℝ := wave (L.coeff k) L.core
```

### `PhyslibColdAtoms.Scattering.LongTail.p`

Slope of the radial wave.

```lean
def PhyslibColdAtoms.Scattering.LongTail.p (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) : ℝ → ℝ
```

Definition:

```lean
noncomputable def p (k : ℝ) : ℝ → ℝ := waveSlope (L.coeff k) L.core
```

### `PhyslibColdAtoms.Scattering.LongTail.isRadialWave`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isRadialWave (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : PhyslibColdAtoms.Scattering.IsRadialWave (L.coeff k) (L.u k) (L.p k)
```

### `PhyslibColdAtoms.Scattering.LongTail.u_core`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.u_core (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) :
  L.u k L.core = 0
```

### `PhyslibColdAtoms.Scattering.LongTail.p_core`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.p_core (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) :
  L.p k L.core = 1
```

### `PhyslibColdAtoms.Scattering.LongTail.cut`

The potential cut off at the radius `R`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.cut (L : PhyslibColdAtoms.Scattering.LongTail) (R : ℝ)
  (hR : L.core ≤ R) : PhyslibColdAtoms.Scattering.ShortRange
```

Definition:

```lean
noncomputable def cut (R : ℝ) (hR : L.core ≤ R) : ShortRange where
  U := fun r => if r ≤ R then L.U r else 0
  core := L.core
  range := R
  bound := L.bound
  core_nonneg := L.core_nonneg
  core_le := hR
  boundedBy := ⟨Measurable.ite measurableSet_Iic L.boundedBy.meas measurable_const, fun r => by
    split_ifs
    · exact L.boundedBy.abs_le r
    · rw [abs_zero]; exact L.boundedBy.nonneg⟩
  eq_zero r hr := by simp [not_le.2 hr]
```

### `PhyslibColdAtoms.Scattering.LongTail.u_eq_cut`

Up to the cut the waves are the same.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.u_eq_cut (L : PhyslibColdAtoms.Scattering.LongTail) {R : ℝ}
  (hR : L.core ≤ R) (k : ℝ) {r : ℝ} (hr : r ∈ Set.Icc L.core R) :
  L.u k r = (L.cut R hR).u k r ∧ L.p k r = (L.cut R hR).p k r
```

Hypotheses:

- `hR : L.core ≤ R`
- `hr : r ∈ Set.Icc L.core R`

### `PhyslibColdAtoms.Scattering.LongTail.sinFactor`

The factor of `sin(kr)/k` in the wave at the distance `r`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.sinFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sinFactor (k r : ℝ) : ℝ :=
  L.p k r * Real.cos (k * r) + k * Real.sin (k * r) * L.u k r
```

### `PhyslibColdAtoms.Scattering.LongTail.cosFactor`

The factor of `cos(kr)` in the wave at the distance `r`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.cosFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cosFactor (k r : ℝ) : ℝ :=
  L.u k r * Real.cos (k * r) - L.p k r * sinOver k r
```

### `PhyslibColdAtoms.Scattering.LongTail.u_eq_factors`

`u = 𝒜 sin(kr)/k + ℬ cos(kr)`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.u_eq_factors (L : PhyslibColdAtoms.Scattering.LongTail)
  (k r : ℝ) :
  L.u k r =
    L.sinFactor k r * PhyslibColdAtoms.Scattering.sinOver k r + L.cosFactor k r * Real.cos (k * r)
```

### `PhyslibColdAtoms.Scattering.LongTail.p_eq_factors`

`u' = 𝒜 cos(kr) - ℬ k sin(kr)`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.p_eq_factors (L : PhyslibColdAtoms.Scattering.LongTail)
  (k r : ℝ) :
  L.p k r = L.sinFactor k r * Real.cos (k * r) - L.cosFactor k r * (k * Real.sin (k * r))
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_u`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_u (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Continuous (L.u k)
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_p`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_p (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Continuous (L.p k)
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_sinFactor`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_sinFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Continuous (L.sinFactor k)
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_cosFactor`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_cosFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Continuous (L.cosFactor k)
```

### `PhyslibColdAtoms.Scattering.LongTail.intervalIntegrable_mul`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.intervalIntegrable_mul
  (L : PhyslibColdAtoms.Scattering.LongTail) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
  IntervalIntegrable (fun s => f s * L.U s) MeasureTheory.volume a b
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.LongTail.sinFactor_sub`

The first factor changes by `∫ cos(ks) U u ds`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.sinFactor_sub (L : PhyslibColdAtoms.Scattering.LongTail)
  (k a b : ℝ) :
  L.sinFactor k b - L.sinFactor k a = ∫ (s : ℝ) in a..b, Real.cos (k * s) * L.u k s * L.U s
```

### `PhyslibColdAtoms.Scattering.LongTail.cosFactor_sub`

The second factor changes by `-∫ sin(ks)/k U u ds`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.cosFactor_sub (L : PhyslibColdAtoms.Scattering.LongTail)
  (k a b : ℝ) :
  L.cosFactor k b - L.cosFactor k a =
    -∫ (s : ℝ) in a..b, PhyslibColdAtoms.Scattering.sinOver k s * L.u k s * L.U s
```

## C. The factors far away

### `PhyslibColdAtoms.Scattering.LongTail.weight`

The weight `(1 + r)²|U|`, which bounds all changes of the factors.

```lean
def PhyslibColdAtoms.Scattering.LongTail.weight (L : PhyslibColdAtoms.Scattering.LongTail) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def weight (r : ℝ) : ℝ := (1 + r) ^ 2 * |L.U r|
```

### `PhyslibColdAtoms.Scattering.LongTail.weight_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.weight_nonneg (L : PhyslibColdAtoms.Scattering.LongTail)
  (r : ℝ) : 0 ≤ L.weight r
```

### `PhyslibColdAtoms.Scattering.LongTail.measurable_weight`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measurable_weight (L : PhyslibColdAtoms.Scattering.LongTail) :
  Measurable L.weight
```

### `PhyslibColdAtoms.Scattering.LongTail.integrableOn_weight`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrableOn_weight
  (L : PhyslibColdAtoms.Scattering.LongTail) :
  MeasureTheory.IntegrableOn L.weight (Set.Ioi L.core) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.LongTail.tail`

What is left of the weight beyond `R`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.tail (L : PhyslibColdAtoms.Scattering.LongTail) (R : ℝ) : ℝ
```

Definition:

```lean
noncomputable def tail (R : ℝ) : ℝ := ∫ r in Ioi R, L.weight r
```

### `PhyslibColdAtoms.Scattering.LongTail.tail_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tail_nonneg (L : PhyslibColdAtoms.Scattering.LongTail)
  (R : ℝ) : 0 ≤ L.tail R
```

### `PhyslibColdAtoms.Scattering.LongTail.integrableOn_weight_of_le`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrableOn_weight_of_le
  (L : PhyslibColdAtoms.Scattering.LongTail) {R : ℝ} (hR : L.core ≤ R) :
  MeasureTheory.IntegrableOn L.weight (Set.Ioi R) MeasureTheory.volume
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.LongTail.integral_weight_le`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_weight_le (L : PhyslibColdAtoms.Scattering.LongTail)
  {a b : ℝ} (ha : L.core ≤ a) (hab : a ≤ b) : ∫ (s : ℝ) in a..b, L.weight s ≤ L.tail a
```

Hypotheses:

- `ha : L.core ≤ a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_tail`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_tail (L : PhyslibColdAtoms.Scattering.LongTail) :
  Filter.Tendsto L.tail Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.LongTail.size`

The size of the two factors together.

```lean
def PhyslibColdAtoms.Scattering.LongTail.size (L : PhyslibColdAtoms.Scattering.LongTail) (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def size (k r : ℝ) : ℝ := |L.sinFactor k r| + |L.cosFactor k r|
```

### `PhyslibColdAtoms.Scattering.LongTail.size_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.size_nonneg (L : PhyslibColdAtoms.Scattering.LongTail)
  (k r : ℝ) : 0 ≤ L.size k r
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_size`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_size (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Continuous (L.size k)
```

### `PhyslibColdAtoms.Scattering.LongTail.abs_u_le`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_u_le (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  {r : ℝ} (hr : 0 ≤ r) : |L.u k r| ≤ (1 + r) * L.size k r
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.abs_integrands_le`

The integrands of the two changes, together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_integrands_le (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) {r : ℝ} (hr : 0 ≤ r) :
  |Real.cos (k * r) * L.u k r * L.U r| ≤ L.weight r * L.size k r ∧
    |PhyslibColdAtoms.Scattering.sinOver k r * L.u k r * L.U r| ≤ L.weight r * L.size k r ∧
      |Real.cos (k * r) * L.u k r * L.U r| +
          |PhyslibColdAtoms.Scattering.sinOver k r * L.u k r * L.U r| ≤
        L.weight r * L.size k r
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.intervalIntegrable_weight_mul`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.intervalIntegrable_weight_mul
  (L : PhyslibColdAtoms.Scattering.LongTail) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
  IntervalIntegrable (fun s => L.weight s * f s) MeasureTheory.volume a b
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.LongTail.abs_factor_sub_le`

The factors change by at most `∫ weight · size`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_factor_sub_le (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
  |L.sinFactor k b - L.sinFactor k a| + |L.cosFactor k b - L.cosFactor k a| ≤
    ∫ (s : ℝ) in a..b, L.weight s * L.size k s
```

Hypotheses:

- `ha : 0 ≤ a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.size_le_two_mul`

Beyond a radius with a small tail the factors at most double.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.size_le_two_mul (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) {R r : ℝ} (hR : L.core ≤ R) (hT : L.tail R ≤ 1 / 2) (hr : R ≤ r) :
  L.size k r ≤ 2 * L.size k R
```

Hypotheses:

- `hR : L.core ≤ R`
- `hT : L.tail R ≤ 1 / 2`
- `hr : R ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.exists_small_tail`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_small_tail (L : PhyslibColdAtoms.Scattering.LongTail)
  {ε : ℝ} (hε : 0 < ε) : ∃ R, L.core ≤ R ∧ ∀ (r : ℝ), R ≤ r → L.tail r ≤ ε
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.LongTail.exists_factor_bound`

**The two factors are bounded**, with one bound for all wave numbers up to `κ`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_factor_bound (L : PhyslibColdAtoms.Scattering.LongTail)
  (κ : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (k : ℝ), |k| ≤ κ → ∀ (r : ℝ), L.core ≤ r → L.size k r ≤ K
```

## D. The outer wave

### `PhyslibColdAtoms.Scattering.LongTail.integrableOn_integrands`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrableOn_integrands
  (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) :
  MeasureTheory.IntegrableOn (fun s => Real.cos (k * s) * L.u k s * L.U s) (Set.Ioi L.core)
      MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn (fun s => PhyslibColdAtoms.Scattering.sinOver k s * L.u k s * L.U s)
      (Set.Ioi L.core) MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.LongTail.outerSin`

The factor of `sin(kr)/k` far away.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outerSin (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def outerSin (k : ℝ) : ℝ :=
  Real.cos (k * L.core) + ∫ s in Ioi L.core, Real.cos (k * s) * L.u k s * L.U s
```

### `PhyslibColdAtoms.Scattering.LongTail.outerCos`

The factor of `cos(kr)` far away.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outerCos (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def outerCos (k : ℝ) : ℝ :=
  -sinOver k L.core - ∫ s in Ioi L.core, sinOver k s * L.u k s * L.U s
```

### `PhyslibColdAtoms.Scattering.LongTail.sinFactor_core`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.sinFactor_core (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : L.sinFactor k L.core = Real.cos (k * L.core)
```

### `PhyslibColdAtoms.Scattering.LongTail.cosFactor_core`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.cosFactor_core (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : L.cosFactor k L.core = -PhyslibColdAtoms.Scattering.sinOver k L.core
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_sinFactor`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_sinFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Filter.Tendsto (L.sinFactor k) Filter.atTop (nhds (L.outerSin k))
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_cosFactor`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_cosFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Filter.Tendsto (L.cosFactor k) Filter.atTop (nhds (L.outerCos k))
```

### `PhyslibColdAtoms.Scattering.LongTail.abs_factor_sub_outer_le`

How far the factors at `r` are from their limits.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_factor_sub_outer_le
  (L : PhyslibColdAtoms.Scattering.LongTail) {k K : ℝ} (hK : ∀ (r : ℝ), L.core ≤ r → L.size k r ≤ K)
  {r : ℝ} (hr : L.core ≤ r) :
  |L.outerSin k - L.sinFactor k r| + |L.outerCos k - L.cosFactor k r| ≤ K * L.tail r
```

Hypotheses:

- `hK : ∀ (r : ℝ), L.core ≤ r → L.size k r ≤ K`
- `hr : L.core ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_factor_mul`

`r` times the tail also goes to zero: this is where `∫ r²|U|` is needed.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_factor_mul (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : Filter.Tendsto (fun r => (L.sinFactor k r - L.outerSin k) * r) Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_u_sub_outer`

**Far away the wave is the free one**: `u - (𝒜 sin(kr)/k + ℬ cos(kr)) → 0`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_u_sub_outer (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) :
  Filter.Tendsto
    (fun r =>
      L.u k r -
        (L.outerSin k * PhyslibColdAtoms.Scattering.sinOver k r + L.outerCos k * Real.cos (k * r)))
    Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Scattering.LongTail.outer_ne_zero`

**The outer wave is never zero**: the two factors do not vanish together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outer_ne_zero (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : L.outerSin k ≠ 0 ∨ L.outerCos k ≠ 0
```

## E. Low energy

### `PhyslibColdAtoms.Scattering.LongTail.sinFactor_eq_cut`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.sinFactor_eq_cut (L : PhyslibColdAtoms.Scattering.LongTail)
  {R : ℝ} (hR : L.core ≤ R) (k : ℝ) : L.sinFactor k R = (L.cut R hR).cosPart k
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_factor_left`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_factor_left
  (L : PhyslibColdAtoms.Scattering.LongTail) {R : ℝ} (hR : L.core ≤ R) :
  (Continuous fun k => L.sinFactor k R) ∧ Continuous fun k => L.cosFactor k R
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_outer`

**The two factors far away are continuous in the wave number.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_outer (L : PhyslibColdAtoms.Scattering.LongTail) :
  Continuous L.outerSin ∧ Continuous L.outerCos
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteringLength`

**The scattering length** of a potential with a tail. It is meaningful when `L.outerSin 0 ≠ 0`,
that is, away from a resonance.

```lean
def PhyslibColdAtoms.Scattering.LongTail.scatteringLength (L : PhyslibColdAtoms.Scattering.LongTail) : ℝ
```

Definition:

```lean
noncomputable def scatteringLength : ℝ := -(L.outerCos 0 / L.outerSin 0)
```

### `PhyslibColdAtoms.Scattering.LongTail.slope_mul_scatteringLength`

`α a = c + ∫ s U u ds` with `α = 1 + ∫ U u ds`, both integrals over all distances.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.slope_mul_scatteringLength
  (L : PhyslibColdAtoms.Scattering.LongTail) (h : L.outerSin 0 ≠ 0) :
  L.outerSin 0 * L.scatteringLength = L.core + ∫ (s : ℝ) in Set.Ioi L.core, s * L.u 0 s * L.U s
```

Hypotheses:

- `h : L.outerSin 0 ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_u_zero_sub`

**The zero-energy wave approaches a straight line that crosses zero at `a`.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_u_zero_sub (L : PhyslibColdAtoms.Scattering.LongTail)
  (h : L.outerSin 0 ≠ 0) :
  Filter.Tendsto (fun r => L.u 0 r - L.outerSin 0 * (r - L.scatteringLength)) Filter.atTop (nhds 0)
```

Hypotheses:

- `h : L.outerSin 0 ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.line_eq_zero`

A straight line that goes to zero is zero.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.line_eq_zero {a b : ℝ}
  (h : Filter.Tendsto (fun r => a * r + b) Filter.atTop (nhds 0)) : a = 0 ∧ b = 0
```

Hypotheses:

- `h : Filter.Tendsto (fun r => a * r + b) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.LongTail.eq_scatteringLength`

**The scattering length is unique**: if a zero-energy wave that vanishes at the core approaches
`C(r - b)` with `C ≠ 0`, then `b = a`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eq_scatteringLength (L : PhyslibColdAtoms.Scattering.LongTail)
  {v q : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.IsRadialWave (L.coeff 0) v q) (h0 : v L.core = 0)
  {b C : ℝ} (hC : C ≠ 0) (hv : Filter.Tendsto (fun r => v r - C * (r - b)) Filter.atTop (nhds 0)) :
  L.outerSin 0 ≠ 0 ∧ b = L.scatteringLength
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialWave (L.coeff 0) v q`
- `h0 : v L.core = 0`
- `hC : C ≠ 0`
- `hv : Filter.Tendsto (fun r => v r - C * (r - b)) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.LongTail.scatteringLength_cut`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteringLength_cut (L : PhyslibColdAtoms.Scattering.LongTail)
  {R : ℝ} (hR : L.core ≤ R) (h : L.sinFactor 0 R ≠ 0) :
  (L.cut R hR).scatteringLength = -(L.cosFactor 0 R / L.sinFactor 0 R)
```

Hypotheses:

- `hR : L.core ≤ R`
- `h : L.sinFactor 0 R ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_cut_scatteringLength`

**Cutting off the tail is allowed**: the scattering lengths of the cut potentials, which have a
finite range, tend to the scattering length of the full one.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_cut_scatteringLength
  (L : PhyslibColdAtoms.Scattering.LongTail) (h : L.outerSin 0 ≠ 0) :
  Filter.Tendsto (fun R => (L.cut (max R L.core) ⋯).scatteringLength) Filter.atTop
    (nhds L.scatteringLength)
```

Hypotheses:

- `h : L.outerSin 0 ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.jost`

`𝒜 - ikℬ`, the factor between the wave and the one with a unit incoming plane wave.

```lean
def PhyslibColdAtoms.Scattering.LongTail.jost (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def jost (k : ℝ) : ℂ := L.outerSin k - Complex.I * (k * L.outerCos k)
```

### `PhyslibColdAtoms.Scattering.LongTail.normSq_jost`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.normSq_jost (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : ‖L.jost k‖ ^ 2 = L.outerSin k ^ 2 + (k * L.outerCos k) ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.jost_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.jost_ne_zero (L : PhyslibColdAtoms.Scattering.LongTail) {k : ℝ}
  (hk : k ≠ 0) : L.jost k ≠ 0
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.amplitude`

**The s-wave scattering amplitude** of a potential with a tail.

```lean
def PhyslibColdAtoms.Scattering.LongTail.amplitude (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ) :
  ℂ
```

Definition:

```lean
noncomputable def amplitude (k : ℝ) : ℂ := L.outerCos k / L.jost k
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_amplitude_wave`

Far away a multiple of the radial wave approaches `sin(kr)/k + f e^{ikr}`: the s-wave part of a
plane wave plus a scattered spherical wave.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_amplitude_wave
  (L : PhyslibColdAtoms.Scattering.LongTail) {k : ℝ} (hk : k ≠ 0) :
  Filter.Tendsto
    (fun r =>
      ↑(L.u k r) / L.jost k -
        (↑(Real.sin (k * r) / k) + L.amplitude k * Complex.exp (Complex.I * ↑(k * r))))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.im_amplitude`

**Optical theorem** for the s-wave: `Im f = k |f|²`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.im_amplitude (L : PhyslibColdAtoms.Scattering.LongTail) {k : ℝ}
  (hk : k ≠ 0) : (L.amplitude k).im = k * ‖L.amplitude k‖ ^ 2
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_amplitude`

**`f → -a`** as `k → 0`, tail or no tail.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_amplitude (L : PhyslibColdAtoms.Scattering.LongTail)
  (h : L.outerSin 0 ≠ 0) : Filter.Tendsto L.amplitude (nhds 0) (nhds ↑(-L.scatteringLength))
```

Hypotheses:

- `h : L.outerSin 0 ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.crossSection`

Total s-wave cross-section `4π|f|²` of two distinguishable atoms.

```lean
def PhyslibColdAtoms.Scattering.LongTail.crossSection (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def crossSection (k : ℝ) : ℝ := 4 * Real.pi * ‖L.amplitude k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_crossSection`

**`σ → 4πa²`** as `k → 0`, tail or no tail.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_crossSection (L : PhyslibColdAtoms.Scattering.LongTail)
  (h : L.outerSin 0 ≠ 0) :
  Filter.Tendsto L.crossSection (nhds 0) (nhds (4 * Real.pi * L.scatteringLength ^ 2))
```

Hypotheses:

- `h : L.outerSin 0 ≠ 0`

## F. A potential of finite range, and a `1/r⁶` tail

### `PhyslibColdAtoms.Scattering.LongTail.ofShortRange`

A potential of finite range has a finite `∫ r²|U|`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.ofShortRange (S : PhyslibColdAtoms.Scattering.ShortRange) :
  PhyslibColdAtoms.Scattering.LongTail
```

Definition:

```lean
noncomputable def ofShortRange (S : ShortRange) : LongTail where
  U := S.U
  core := S.core
  bound := S.bound
  core_nonneg := S.core_nonneg
  boundedBy := S.boundedBy
  integrable := by
    have h1 : IntegrableOn (fun r => S.range ^ 2 * S.bound) (Ioc S.core S.range) :=
      integrableOn_const (by simp)
    have h2 : IntegrableOn (fun r => r ^ 2 * |S.U r|) (Ioc S.core S.range) := by
      have hU := S.boundedBy.meas
      refine h1.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 ≤ r := S.core_nonneg.trans hr.1.le
      rw [Real.norm_of_nonneg (by positivity)]
      have := S.boundedBy.abs_le r
      have := hr.2
      gcongr
    refine h2.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
    have : S.range < r := by
      by_contra hcon
      exact hr.2 ⟨hr.1, not_lt.1 hcon⟩
    rw [S.eq_zero r this, abs_zero, mul_zero]
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteringLength_ofShortRange`

For a potential of finite range this is the scattering length from before.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteringLength_ofShortRange
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hp : S.p 0 S.range ≠ 0) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange S).scatteringLength = S.scatteringLength
```

Hypotheses:

- `hp : S.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.integrable_of_inv_six`

**A `1/r⁶` tail is allowed.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrable_of_inv_six {U : ℝ → ℝ} {M D c R : ℝ}
  (hU : PhyslibColdAtoms.Scattering.BoundedBy U M) (hc : 0 ≤ c) (hR : 0 < R)
  (h : ∀ (r : ℝ), R ≤ r → |U r| ≤ D / r ^ 6) :
  MeasureTheory.IntegrableOn (fun r => r ^ 2 * |U r|) (Set.Ioi c) MeasureTheory.volume
```

Hypotheses:

- `hU : PhyslibColdAtoms.Scattering.BoundedBy U M`
- `hc : 0 ≤ c`
- `hR : 0 < R`
- `h : ∀ (r : ℝ), R ≤ r → |U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.tail_le_of_inv_six`

**What a `1/r⁶` tail beyond `R` can do** falls like `R⁻³`; with `abs_factor_sub_outer_le` this is
the error of a cut at `R`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tail_le_of_inv_six (L : PhyslibColdAtoms.Scattering.LongTail)
  {D R : ℝ} (hR : 1 ≤ R) (hc : L.core ≤ R) (h : ∀ (r : ℝ), R ≤ r → |L.U r| ≤ D / r ^ 6) :
  L.tail R ≤ 4 * D / (3 * R ^ 3)
```

Hypotheses:

- `hR : 1 ≤ R`
- `hc : L.core ≤ R`
- `h : ∀ (r : ℝ), R ≤ r → |L.U r| ≤ D / r ^ 6`
