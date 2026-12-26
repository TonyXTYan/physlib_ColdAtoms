# The partial waves at a fixed distance as smooth functions of the energy

Module `PhyslibColdAtoms.Scattering.EnergySlopes`, source [`PhyslibColdAtoms/Scattering/EnergySlopes.lean`](../../../PhyslibColdAtoms/Scattering/EnergySlopes.lean).

## Overview

`RegularWave` solves the radial equation by repeated integrals from the core outwards. Up to a fixed distance `b` this is an
equation `v = f₀ + K_U v - k² K₁ v` between bounded functions, whose operator can be inverted at every `k`. So the wave and its
slope at a fixed distance are smooth functions of `k`, even though the potential may jump.

## Key results

* `gainOp` : the operator `K_W`; `isUnit_one_sub_gainOp` : `1 - K_W` can be inverted.
* `LongTail.contDiff_radial` : **each partial wave and its slope at a fixed distance are smooth in `k`**.

### `PhyslibColdAtoms.Scattering.isUnit_one_sub_of_pow`

`1 - T` can be inverted if a power of `T` is small.

```lean
theorem PhyslibColdAtoms.Scattering.isUnit_one_sub_of_pow.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {T : X →L[ℝ] X} {n : ℕ} (h : ‖T ^ (n + 1)‖ < 1) :
  IsUnit (1 - T)
```

Hypotheses:

- `[CompleteSpace X]`
- `h : ‖T ^ (n + 1)‖ < 1`

### `PhyslibColdAtoms.Scattering.contDiff_inverse_apply`

The solution of a linear equation is as smooth as the operator.

```lean
theorem PhyslibColdAtoms.Scattering.contDiff_inverse_apply.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {n : WithTop ℕ∞} (A B : X →L[ℝ] X) (y : X)
  (hu : ∀ (k : ℝ), IsUnit (A + k ^ 2 • B)) : ContDiff ℝ n fun k => (Ring.inverse (A + k ^ 2 • B)) y
```

Hypotheses:

- `[CompleteSpace X]`
- `hu : ∀ (k : ℝ), IsUnit (A + k ^ 2 • B)`

### `PhyslibColdAtoms.Scattering.clip`

The nearest point between `c` and `b`.

```lean
def PhyslibColdAtoms.Scattering.clip (c b r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def clip (c b r : ℝ) : ℝ := max c (min b r)
```

### `PhyslibColdAtoms.Scattering.continuous_clip`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_clip {c b : ℝ} :
  Continuous (PhyslibColdAtoms.Scattering.clip c b)
```

### `PhyslibColdAtoms.Scattering.clip_mem`

```lean
theorem PhyslibColdAtoms.Scattering.clip_mem {c b : ℝ} (hcb : c ≤ b) (r : ℝ) :
  PhyslibColdAtoms.Scattering.clip c b r ∈ Set.Icc c b
```

Hypotheses:

- `hcb : c ≤ b`

### `PhyslibColdAtoms.Scattering.clip_of_mem`

```lean
theorem PhyslibColdAtoms.Scattering.clip_of_mem {c b r : ℝ} (hr : r ∈ Set.Icc c b) :
  PhyslibColdAtoms.Scattering.clip c b r = r
```

Hypotheses:

- `hr : r ∈ Set.Icc c b`

### `PhyslibColdAtoms.Scattering.abs_gainSlope_le'`

```lean
theorem PhyslibColdAtoms.Scattering.abs_gainSlope_le' {d : ℕ} {W : ℝ → ℝ} {M c : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (x : BoundedContinuousFunction ℝ ℝ)
  {t : ℝ} (ht : c ≤ t) : |PhyslibColdAtoms.Scattering.gainSlope d W (⇑x) c t| ≤ M * ‖x‖ * (t - c)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : 0 ≤ c`
- `ht : c ≤ t`

### `PhyslibColdAtoms.Scattering.gainFun`

One repeated integral, up to the distance `b`.

```lean
def PhyslibColdAtoms.Scattering.gainFun (d : ℕ) (W : ℝ → ℝ) (c b : ℝ) (x : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gainFun (d : ℕ) (W : ℝ → ℝ) (c b : ℝ) (x : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in c..clip c b r, gainSlope d W x c t
```

### `PhyslibColdAtoms.Scattering.continuous_gainFun`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_gainFun {d : ℕ} {W : ℝ → ℝ} {M c b : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c)
  (x : BoundedContinuousFunction ℝ ℝ) : Continuous (PhyslibColdAtoms.Scattering.gainFun d W c b ⇑x)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.abs_gainFun_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_gainFun_le {d : ℕ} {W : ℝ → ℝ} {M c b : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b)
  (x : BoundedContinuousFunction ℝ ℝ) (r : ℝ) :
  ‖PhyslibColdAtoms.Scattering.gainFun d W c b (⇑x) r‖ ≤ M * (b - c) ^ 2 * ‖x‖
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : 0 ≤ c`
- `hcb : c ≤ b`

### `PhyslibColdAtoms.Scattering.gained_add`

```lean
theorem PhyslibColdAtoms.Scattering.gained_add {d : ℕ} {W : ℝ → ℝ} {M c : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {x y : ℝ → ℝ} (hx : Continuous x)
  (hy : Continuous y) (r : ℝ) :
  PhyslibColdAtoms.Scattering.gained d W (fun s => x s + y s) c r =
    PhyslibColdAtoms.Scattering.gained d W x c r + PhyslibColdAtoms.Scattering.gained d W y c r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hx : Continuous x`
- `hy : Continuous y`

### `PhyslibColdAtoms.Scattering.gained_smul`

```lean
theorem PhyslibColdAtoms.Scattering.gained_smul {d : ℕ} {W : ℝ → ℝ} {c : ℝ} (m : ℝ) (x : ℝ → ℝ) (r : ℝ) :
  PhyslibColdAtoms.Scattering.gained d W (fun s => m * x s) c r =
    m * PhyslibColdAtoms.Scattering.gained d W x c r
```

### `PhyslibColdAtoms.Scattering.gainSlope_eq`

```lean
theorem PhyslibColdAtoms.Scattering.gainSlope_eq {d : ℕ} {c : ℝ} (W x : ℝ → ℝ) (t : ℝ) :
  PhyslibColdAtoms.Scattering.gainSlope d W x c t =
    PhyslibColdAtoms.Scattering.gained d W x c (max c t) / max c t ^ d
```

### `PhyslibColdAtoms.Scattering.gainOp`

**The operator of repeated integrals.**

```lean
def PhyslibColdAtoms.Scattering.gainOp {W : ℝ → ℝ} {M c b : ℝ} (d : ℕ)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) :
  BoundedContinuousFunction ℝ ℝ →L[ℝ] BoundedContinuousFunction ℝ ℝ
```

Definition:

```lean
noncomputable def gainOp (d : ℕ) (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup (gainFun d W c b x) (continuous_gainFun hW hc x) _
        (abs_gainFun_le hW hc hcb x)
      map_add' := fun x y => by
        ext r
        change gainFun d W c b (fun s => x s + y s) r = gainFun d W c b x r + gainFun d W c b y r
        rw [gainFun, gainFun, gainFun, ← intervalIntegral.integral_add
          ((continuous_gainSlope hW x.continuous hc).intervalIntegrable _ _) ((continuous_gainSlope hW y.continuous hc).intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun t _ => by
          simp only [gainSlope_eq, gained_add hW x.continuous y.continuous, add_div]
      map_smul' := fun m x => by
        ext r
        change gainFun d W c b (fun s => m * x s) r = m * gainFun d W c b x r
        rw [gainFun, gainFun, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by simp only [gainSlope_eq, gained_smul, mul_div_assoc] }
    (M * (b - c) ^ 2) fun x => (BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg hW.nonneg (sq_nonneg _)) (norm_nonneg _))).2 fun r => abs_gainFun_le hW hc hcb x r
```

### `PhyslibColdAtoms.Scattering.gainOp_apply`

```lean
theorem PhyslibColdAtoms.Scattering.gainOp_apply {d : ℕ} {W : ℝ → ℝ} {M c b : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b)
  (x : BoundedContinuousFunction ℝ ℝ) (r : ℝ) :
  ((PhyslibColdAtoms.Scattering.gainOp d hW hc hcb) x) r =
    PhyslibColdAtoms.Scattering.gainFun d W c b (⇑x) r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : 0 ≤ c`
- `hcb : c ≤ b`

### `PhyslibColdAtoms.Scattering.gained_congr'`

```lean
theorem PhyslibColdAtoms.Scattering.gained_congr' {d : ℕ} {W : ℝ → ℝ} {c : ℝ} {x y : ℝ → ℝ} {t : ℝ}
  (ht : c ≤ t) (h : ∀ s ∈ Set.Icc c t, x s = y s) :
  PhyslibColdAtoms.Scattering.gained d W x c t = PhyslibColdAtoms.Scattering.gained d W y c t
```

Hypotheses:

- `ht : c ≤ t`
- `h : ∀ s ∈ Set.Icc c t, x s = y s`

### `PhyslibColdAtoms.Scattering.gainOp_pow_apply`

Repeating the operator gives the terms of the wave.

```lean
theorem PhyslibColdAtoms.Scattering.gainOp_pow_apply {d : ℕ} {W : ℝ → ℝ} {M c b : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b)
  (x : BoundedContinuousFunction ℝ ℝ) (n : ℕ) (r : ℝ) :
  r ∈ Set.Icc c b →
    ((PhyslibColdAtoms.Scattering.gainOp d hW hc hcb ^ n) x) r =
      PhyslibColdAtoms.Scattering.regTerm d W c (⇑x) n r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : 0 ≤ c`
- `hcb : c ≤ b`
- `r ∈ Set.Icc c b`

### `PhyslibColdAtoms.Scattering.isUnit_one_sub_gainOp`

**`1 - K_W` can be inverted**, however large the potential is.

```lean
theorem PhyslibColdAtoms.Scattering.isUnit_one_sub_gainOp {d : ℕ} {W : ℝ → ℝ} {M c b : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) :
  IsUnit (1 - PhyslibColdAtoms.Scattering.gainOp d hW hc hcb)
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hc : 0 ≤ c`
- `hcb : c ≤ b`

### `PhyslibColdAtoms.Scattering.gained_sub_const`

The operators for `W` and `W - m`.

```lean
theorem PhyslibColdAtoms.Scattering.gained_sub_const {d : ℕ} {W : ℝ → ℝ} {M c : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (m : ℝ) {x : ℝ → ℝ} (hx : Continuous x) (r : ℝ) :
  PhyslibColdAtoms.Scattering.gained d (fun s => W s - m) x c r =
    PhyslibColdAtoms.Scattering.gained d W x c r -
      m * PhyslibColdAtoms.Scattering.gained d (fun x => 1) x c r
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hx : Continuous x`

### `PhyslibColdAtoms.Scattering.gainAt`

The gained slope at a fixed distance as a linear map.

```lean
def PhyslibColdAtoms.Scattering.gainAt {W : ℝ → ℝ} {M c b : ℝ} (d : ℕ)
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) :
  BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ
```

Definition:

```lean
noncomputable def gainAt (d : ℕ) (hW : BoundedBy W M) (hc : 0 ≤ c) (hcb : c ≤ b) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => gained d W x c b
      map_add' := fun x y => gained_add hW x.continuous y.continuous b
      map_smul' := fun m x => gained_smul m x b } (b ^ d * M * (b - c)) fun x => by
    have h1 : ∀ s ∈ Ι c b, ‖s ^ d * (W s * x s)‖ ≤ b ^ d * (M * ‖x‖) := fun s hs => by
      rw [uIoc_of_le hcb] at hs
      have hs0 : 0 ≤ s := hc.trans hs.1.le
      have hb0 : 0 ≤ b := hs0.trans hs.2
      rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hs0]
      have h2 := hW.abs_le s
      have h3 := x.norm_coe_le_norm s
      have := hW.nonneg
      have := hs.2
      rw [Real.norm_eq_abs]
      gcongr
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 hcb)]
    ring
```

### `PhyslibColdAtoms.Scattering.LongTail.contDiff_regular`

**Each partial wave and its slope at a fixed distance are smooth functions of the wave number.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.contDiff_regular (L : PhyslibColdAtoms.Scattering.LongTail)
  (d : ℕ) {b : ℝ} (hb : L.core ≤ b) {n : WithTop ℕ∞} :
  (ContDiff ℝ n fun k => L.regular d k b) ∧ ContDiff ℝ n fun k => L.flux d k b
```

Hypotheses:

- `hb : L.core ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.contDiff_radial`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.contDiff_radial (L : PhyslibColdAtoms.Scattering.LongTail)
  (l : ℕ) {b : ℝ} (hb : L.core ≤ b) {n : WithTop ℕ∞} :
  (ContDiff ℝ n fun k => L.radial l k b) ∧ ContDiff ℝ n fun k => L.radialSlope l k b
```

Hypotheses:

- `hb : L.core ≤ b`
