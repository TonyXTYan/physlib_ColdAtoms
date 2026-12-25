# A wave of two atoms that is exactly one far away

Module `PhyslibColdAtoms.DiluteGas.PairTrial`, source [`PhyslibColdAtoms/DiluteGas/PairTrial.lean`](../../../PhyslibColdAtoms/DiluteGas/PairTrial.lean).

## Overview

The zero-energy wave of a pair, `ψ₀ = 1 - a/r` beyond the range, has the lowest energy near the other
atom, but it reaches its value `1` only at infinity. For many atoms in a box a wave is needed that is
exactly `1` beyond some distance, is zero in the hard core with a continuous slope, and costs hardly more.
Such a wave is `f = T(ψ₀)`, where `T` flattens the ends of the interval `[0, 1]` and has a slope of at
most `1/(1-4η)`.

## Key results

* `hasFDerivAt_radial` : the gradient of a function of the distance.
* `flatten` : the function `T`.
* `pairTrial` : the wave `f`; `contDiff_pairTrial`, `pairTrial_eq_one`, `pairTrial_eq_zero`.
* `lintegral_pairTrial_le` : `∫ (|∇f|² + U f²) d³x ≤ 4πa/(1-4η)²`.

## A. Functions of the distance

### `PhyslibColdAtoms.DiluteGas.dotL`

`∑ₐ xₐ dxₐ`.

```lean
def PhyslibColdAtoms.DiluteGas.dotL (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.Pos 3 →L[ℝ] ℝ
```

Definition:

```lean
noncomputable def dotL (x : Pos 3) : Pos 3 →L[ℝ] ℝ :=
  ∑ a, x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a
```

### `PhyslibColdAtoms.DiluteGas.dotL_single`

```lean
theorem PhyslibColdAtoms.DiluteGas.dotL_single (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  (PhyslibColdAtoms.DiluteGas.dotL x) (Pi.single a 1) = x a
```

### `PhyslibColdAtoms.DiluteGas.continuous_dotL`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_dotL : Continuous PhyslibColdAtoms.DiluteGas.dotL
```

### `PhyslibColdAtoms.DiluteGas.eucl_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_eq_zero {x : PhyslibColdAtoms.ManyAtoms.Pos 3} :
  PhyslibColdAtoms.DiluteGas.eucl x = 0 ↔ x = 0
```

### `PhyslibColdAtoms.DiluteGas.eucl_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_pos {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : x ≠ 0) :
  0 < PhyslibColdAtoms.DiluteGas.eucl x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.DiluteGas.norm_le_eucl`

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_le_eucl (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ‖x‖ ≤ PhyslibColdAtoms.DiluteGas.eucl x
```

### `PhyslibColdAtoms.DiluteGas.eucl_le_norm`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_le_norm (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.eucl x ≤ 2 * ‖x‖
```

### `PhyslibColdAtoms.DiluteGas.norm_dotL_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_dotL_le (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ‖PhyslibColdAtoms.DiluteGas.dotL x‖ ≤ 3 * PhyslibColdAtoms.DiluteGas.eucl x
```

### `PhyslibColdAtoms.DiluteGas.hasFDerivAt_eucl`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasFDerivAt_eucl {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : x ≠ 0) :
  HasFDerivAt PhyslibColdAtoms.DiluteGas.eucl
    ((PhyslibColdAtoms.DiluteGas.eucl x)⁻¹ • PhyslibColdAtoms.DiluteGas.dotL x) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.DiluteGas.hasFDerivAt_radial`

**A function `F(r)` of the distance is continuously differentiable in space** if it is so for `r > 0`
and `F(r) - F(0) = O(r²)`, `F'(r) = O(r)` near the origin. The derivative is `(F'(r)/r) x·dx`.

```lean
theorem PhyslibColdAtoms.DiluteGas.hasFDerivAt_radial {F F' : ℝ → ℝ} {C ρ : ℝ} (hρ : 0 < ρ)
  (hF : ∀ (r : ℝ), 0 < r → HasDerivAt F (F' r) r) (hF' : ContinuousOn F' (Set.Ioi 0))
  (h1 : ∀ (r : ℝ), 0 < r → r < ρ → |F r - F 0| ≤ C * r ^ 2)
  (h2 : ∀ (r : ℝ), 0 < r → r < ρ → |F' r| ≤ C * r) :
  (Continuous fun x =>
      (F' (PhyslibColdAtoms.DiluteGas.eucl x) / PhyslibColdAtoms.DiluteGas.eucl x) •
        PhyslibColdAtoms.DiluteGas.dotL x) ∧
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      HasFDerivAt (fun x => F (PhyslibColdAtoms.DiluteGas.eucl x))
        ((F' (PhyslibColdAtoms.DiluteGas.eucl x) / PhyslibColdAtoms.DiluteGas.eucl x) •
          PhyslibColdAtoms.DiluteGas.dotL x)
        x
```

Hypotheses:

- `hρ : 0 < ρ`
- `hF : ∀ (r : ℝ), 0 < r → HasDerivAt F (F' r) r`
- `hF' : ContinuousOn F' (Set.Ioi 0)`
- `h1 : ∀ (r : ℝ), 0 < r → r < ρ → |F r - F 0| ≤ C * r ^ 2`
- `h2 : ∀ (r : ℝ), 0 < r → r < ρ → |F' r| ≤ C * r`

### `PhyslibColdAtoms.DiluteGas.sum_sq_radial`

```lean
theorem PhyslibColdAtoms.DiluteGas.sum_sq_radial (c : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ∑ a,
      ((c / PhyslibColdAtoms.DiluteGas.eucl x) • PhyslibColdAtoms.DiluteGas.dotL x)
          (Pi.single a 1) ^
        2 ≤
    c ^ 2
```

## B. Flattening the ends of an interval

### `PhyslibColdAtoms.DiluteGas.ramp`

A ramp: zero up to `η`, one between `2η` and `1 - 2η`, zero from `1 - η` on.

```lean
def PhyslibColdAtoms.DiluteGas.ramp (η s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def ramp (η s : ℝ) : ℝ := max 0 (min 1 (min ((s - η) / η) ((1 - η - s) / η)))
```

### `PhyslibColdAtoms.DiluteGas.continuous_ramp`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_ramp (η : ℝ) : Continuous (PhyslibColdAtoms.DiluteGas.ramp η)
```

### `PhyslibColdAtoms.DiluteGas.ramp_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.ramp_nonneg (η s : ℝ) : 0 ≤ PhyslibColdAtoms.DiluteGas.ramp η s
```

### `PhyslibColdAtoms.DiluteGas.ramp_le_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.ramp_le_one (η s : ℝ) : PhyslibColdAtoms.DiluteGas.ramp η s ≤ 1
```

### `PhyslibColdAtoms.DiluteGas.ramp_eq_zero_left`

```lean
theorem PhyslibColdAtoms.DiluteGas.ramp_eq_zero_left {η s : ℝ} (hη : 0 < η) (hs : s ≤ η) :
  PhyslibColdAtoms.DiluteGas.ramp η s = 0
```

Hypotheses:

- `hη : 0 < η`
- `hs : s ≤ η`

### `PhyslibColdAtoms.DiluteGas.ramp_eq_zero_right`

```lean
theorem PhyslibColdAtoms.DiluteGas.ramp_eq_zero_right {η s : ℝ} (hη : 0 < η) (hs : 1 - η ≤ s) :
  PhyslibColdAtoms.DiluteGas.ramp η s = 0
```

Hypotheses:

- `hη : 0 < η`
- `hs : 1 - η ≤ s`

### `PhyslibColdAtoms.DiluteGas.ramp_eq_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.ramp_eq_one {η s : ℝ} (hη : 0 < η) (h1 : 2 * η ≤ s)
  (h2 : s ≤ 1 - 2 * η) : PhyslibColdAtoms.DiluteGas.ramp η s = 1
```

Hypotheses:

- `hη : 0 < η`
- `h1 : 2 * η ≤ s`
- `h2 : s ≤ 1 - 2 * η`

### `PhyslibColdAtoms.DiluteGas.rampArea`

The area under the ramp.

```lean
def PhyslibColdAtoms.DiluteGas.rampArea (η : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rampArea (η : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, ramp η s
```

### `PhyslibColdAtoms.DiluteGas.rampArea_ge`

```lean
theorem PhyslibColdAtoms.DiluteGas.rampArea_ge {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  1 - 4 * η ≤ PhyslibColdAtoms.DiluteGas.rampArea η
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.flatten`

**The function `T`**: zero up to `η`, one from `1 - η` on, with a slope of at most `1/(1-4η)`.

```lean
def PhyslibColdAtoms.DiluteGas.flatten (η s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def flatten (η s : ℝ) : ℝ := (∫ t in (0 : ℝ)..s, ramp η t) / rampArea η
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_flatten`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_flatten (η s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.DiluteGas.flatten η)
    (PhyslibColdAtoms.DiluteGas.ramp η s / PhyslibColdAtoms.DiluteGas.rampArea η) s
```

### `PhyslibColdAtoms.DiluteGas.rampArea_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.rampArea_pos {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  0 < PhyslibColdAtoms.DiluteGas.rampArea η
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.slope_flatten_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.slope_flatten_le {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (s : ℝ) :
  PhyslibColdAtoms.DiluteGas.ramp η s / PhyslibColdAtoms.DiluteGas.rampArea η ≤ 1 / (1 - 4 * η)
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.slope_flatten_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.slope_flatten_nonneg {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (s : ℝ) :
  0 ≤ PhyslibColdAtoms.DiluteGas.ramp η s / PhyslibColdAtoms.DiluteGas.rampArea η
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.flatten_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.flatten_eq_zero {η : ℝ} (hη : 0 < η) {s : ℝ} (hs : s ≤ η) :
  PhyslibColdAtoms.DiluteGas.flatten η s = 0
```

Hypotheses:

- `hη : 0 < η`
- `hs : s ≤ η`

### `PhyslibColdAtoms.DiluteGas.flatten_eq_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.flatten_eq_one {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) {s : ℝ}
  (hs : 1 - η ≤ s) : PhyslibColdAtoms.DiluteGas.flatten η s = 1
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hs : 1 - η ≤ s`

### `PhyslibColdAtoms.DiluteGas.flatten_mono`

```lean
theorem PhyslibColdAtoms.DiluteGas.flatten_mono {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  Monotone (PhyslibColdAtoms.DiluteGas.flatten η)
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.flatten_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.flatten_nonneg {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (s : ℝ) :
  0 ≤ PhyslibColdAtoms.DiluteGas.flatten η s
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.flatten_le_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.flatten_le_one {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (s : ℝ) :
  PhyslibColdAtoms.DiluteGas.flatten η s ≤ 1
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.abs_flatten_sub_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_flatten_sub_le {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (s t : ℝ) :
  |PhyslibColdAtoms.DiluteGas.flatten η s - PhyslibColdAtoms.DiluteGas.flatten η t| ≤
    1 / (1 - 4 * η) * |s - t|
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.flatten_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.flatten_le {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) {s : ℝ} (hs : 0 ≤ s) :
  PhyslibColdAtoms.DiluteGas.flatten η s ≤ 1 / (1 - 4 * η) * s
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hs : 0 ≤ s`

## C. The zero-energy wave of a repulsive pair

### `PhyslibColdAtoms.DiluteGas.pR_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.pR_pos (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) : 0 < S.p 0 S.range
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.DiluteGas.p_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.p_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core ≤ r) : S.p 0 r ≤ S.p 0 S.range
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_pairWave`

The slope of `ψ₀`.

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_pairWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core < r) :
  HasDerivAt S.pairWave ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2)) r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core < r`

### `PhyslibColdAtoms.DiluteGas.pairWave_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairWave_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core < r) : 0 ≤ S.pairWave r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core < r`

### `PhyslibColdAtoms.DiluteGas.u_sub_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.u_sub_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {r : ℝ} (hr : S.core ≤ r) :
  S.u 0 r ≤ (r - S.core) * S.p 0 S.range
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : S.core ≤ r`

### `PhyslibColdAtoms.DiluteGas.p_sub_one_le`

Without a core, `u'(r) - 1 = O(r²)` near the other atom.

```lean
theorem PhyslibColdAtoms.DiluteGas.p_sub_one_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hc : S.core = 0) {r : ℝ} (hr : 0 ≤ r) :
  S.p 0 r - 1 ≤ S.bound * S.p 0 S.range * r ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hc : S.core = 0`
- `hr : 0 ≤ r`

### `PhyslibColdAtoms.DiluteGas.integral_pairWave_le`

**The energy of the zero-energy wave** outside any radius beyond the core: at most `a`.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_pairWave_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {c R : ℝ} (hc : S.core < c) (hcR : c ≤ R)
  (hR : S.range ≤ R) :
  ∫ (r : ℝ) in c..R, S.U r * S.u 0 r ^ 2 + (S.p 0 r - S.u 0 r / r) ^ 2 ≤
    S.p 0 S.range ^ 2 * S.scatteringLength
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hc : S.core < c`
- `hcR : c ≤ R`
- `hR : S.range ≤ R`

## D. The wave `f = T(ψ₀)`

### `PhyslibColdAtoms.DiluteGas.pairTrial`

**A wave of two atoms** that is one beyond some distance and zero in the core.

```lean
def PhyslibColdAtoms.DiluteGas.pairTrial (S : PhyslibColdAtoms.Scattering.ShortRange) (η r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairTrial (S : ShortRange) (η r : ℝ) : ℝ :=
  if r = 0 then (if S.core = 0 then flatten η (1 / S.p 0 S.range) else 0)
  else if r ≤ S.core then 0 else flatten η (S.pairWave r)
```

### `PhyslibColdAtoms.DiluteGas.pairTrialSlope`

Its slope.

```lean
def PhyslibColdAtoms.DiluteGas.pairTrialSlope (S : PhyslibColdAtoms.Scattering.ShortRange) (η r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairTrialSlope (S : ShortRange) (η r : ℝ) : ℝ :=
  if r ≤ S.core then 0 else ramp η (S.pairWave r) / rampArea η *
    ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2))
```

### `PhyslibColdAtoms.DiluteGas.trialRange`

Beyond this distance the wave is one.

```lean
def PhyslibColdAtoms.DiluteGas.trialRange (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) : ℝ
```

Definition:

```lean
noncomputable def trialRange (S : ShortRange) (η : ℝ) : ℝ := max S.range (S.scatteringLength / η)
```

### `PhyslibColdAtoms.DiluteGas.pairTrial_of_lt`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrial_of_lt (S : PhyslibColdAtoms.Scattering.ShortRange) {η r : ℝ}
  (hr : S.core < r) :
  PhyslibColdAtoms.DiluteGas.pairTrial S η r = PhyslibColdAtoms.DiluteGas.flatten η (S.pairWave r)
```

Hypotheses:

- `hr : S.core < r`

### `PhyslibColdAtoms.DiluteGas.pairTrialSlope_of_lt`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrialSlope_of_lt (S : PhyslibColdAtoms.Scattering.ShortRange)
  {η r : ℝ} (hr : S.core < r) :
  PhyslibColdAtoms.DiluteGas.pairTrialSlope S η r =
    PhyslibColdAtoms.DiluteGas.ramp η (S.pairWave r) / PhyslibColdAtoms.DiluteGas.rampArea η *
      ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2))
```

Hypotheses:

- `hr : S.core < r`

### `PhyslibColdAtoms.DiluteGas.pairTrial_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrial_eq_zero (S : PhyslibColdAtoms.Scattering.ShortRange) {η r : ℝ}
  (h0 : 0 ≤ r) (hr : r < S.core) : PhyslibColdAtoms.DiluteGas.pairTrial S η r = 0
```

Hypotheses:

- `h0 : 0 ≤ r`
- `hr : r < S.core`

### `PhyslibColdAtoms.DiluteGas.measurable_pairTrialSlope`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_pairTrialSlope (S : PhyslibColdAtoms.Scattering.ShortRange)
  {η : ℝ} : Measurable (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η)
```

### `PhyslibColdAtoms.DiluteGas.pairTrial_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrial_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) (r : ℝ) : 0 ≤ PhyslibColdAtoms.DiluteGas.pairTrial S η r
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.pairTrial_le_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrial_le_one (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) (r : ℝ) : PhyslibColdAtoms.DiluteGas.pairTrial S η r ≤ 1
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.scatteringLength_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.scatteringLength_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) : 0 ≤ S.scatteringLength
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

### `PhyslibColdAtoms.DiluteGas.pairWave_ge`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairWave_ge (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) {r : ℝ}
  (hr : PhyslibColdAtoms.DiluteGas.trialRange S η < r) : 1 - η ≤ S.pairWave r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hr : PhyslibColdAtoms.DiluteGas.trialRange S η < r`

### `PhyslibColdAtoms.DiluteGas.pairTrial_eq_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrial_eq_one (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) {r : ℝ}
  (hr : PhyslibColdAtoms.DiluteGas.trialRange S η < r) :
  PhyslibColdAtoms.DiluteGas.pairTrial S η r = 1
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hr : PhyslibColdAtoms.DiluteGas.trialRange S η < r`

### `PhyslibColdAtoms.DiluteGas.pairTrialSlope_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrialSlope_eq_zero (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) {r : ℝ}
  (hr : PhyslibColdAtoms.DiluteGas.trialRange S η < r) :
  PhyslibColdAtoms.DiluteGas.pairTrialSlope S η r = 0
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hr : PhyslibColdAtoms.DiluteGas.trialRange S η < r`

### `PhyslibColdAtoms.DiluteGas.pairWave_le_near`

Near a hard core the wave is zero.

```lean
theorem PhyslibColdAtoms.DiluteGas.pairWave_le_near (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) {r : ℝ}
  (hr : S.core < r) (hr2 : r < S.core * (1 + η)) : S.pairWave r ≤ η
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hr : S.core < r`
- `hr2 : r < S.core * (1 + η)`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_pairTrial`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_pairTrial (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) {r : ℝ}
  (hr : 0 < r) :
  HasDerivAt (PhyslibColdAtoms.DiluteGas.pairTrial S η)
    (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η r) r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hr : 0 < r`

### `PhyslibColdAtoms.DiluteGas.continuousOn_pairTrialSlope`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuousOn_pairTrialSlope (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  ContinuousOn (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η) (Set.Ioi 0)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.pairTrial_near`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairTrial_near (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) {r : ℝ}
  (hr : 0 < r) (hc : S.core = 0) :
  |PhyslibColdAtoms.DiluteGas.pairTrial S η r - PhyslibColdAtoms.DiluteGas.pairTrial S η 0| ≤
      1 / (1 - 4 * η) * S.bound * r ^ 2 ∧
    |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η r| ≤ 1 / (1 - 4 * η) * S.bound * r
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hr : 0 < r`
- `hc : S.core = 0`

### `PhyslibColdAtoms.DiluteGas.hasFDerivAt_pairTrial`

The wave is continuously differentiable in space.

```lean
theorem PhyslibColdAtoms.DiluteGas.hasFDerivAt_pairTrial (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  (Continuous fun x =>
      (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η (PhyslibColdAtoms.DiluteGas.eucl x) /
          PhyslibColdAtoms.DiluteGas.eucl x) •
        PhyslibColdAtoms.DiluteGas.dotL x) ∧
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      HasFDerivAt
        (fun x => PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl x))
        ((PhyslibColdAtoms.DiluteGas.pairTrialSlope S η (PhyslibColdAtoms.DiluteGas.eucl x) /
            PhyslibColdAtoms.DiluteGas.eucl x) •
          PhyslibColdAtoms.DiluteGas.dotL x)
        x
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.contDiff_pairTrial`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_pairTrial (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  ContDiff ℝ 1 fun x => PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl x)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.pairDensity_nonneg`

The energy density of the wave, `|f'|² + U f²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.pairDensity_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η r : ℝ} (hr : 0 ≤ r) :
  0 ≤
    PhyslibColdAtoms.DiluteGas.pairTrialSlope S η r ^ 2 +
      S.U r * PhyslibColdAtoms.DiluteGas.pairTrial S η r ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hr : 0 ≤ r`

### `PhyslibColdAtoms.DiluteGas.lintegral_radial_pairTrial_le`

**The energy of the wave**, first along the distance: `∫ r² (|f'|² + U f²) dr ≤ a/(1-4η)²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_radial_pairTrial_le
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) :
  ∫⁻ (r : ℝ) in Set.Ioi 0,
      ENNReal.ofReal
        (r ^ 2 *
          (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η r ^ 2 +
            S.U r * PhyslibColdAtoms.DiluteGas.pairTrial S η r ^ 2)) ≤
    ENNReal.ofReal ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.measurable_pairTrial`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_pairTrial (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  Measurable fun x => PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl x)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.lintegral_pairTrial_le`

**The energy of the wave in space**: `∫ (|∇f|² + U f²) d³x ≤ 4πa/(1-4η)²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_pairTrial_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
        (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η (PhyslibColdAtoms.DiluteGas.eucl x) ^ 2 +
          S.U (PhyslibColdAtoms.DiluteGas.eucl x) *
            PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl x) ^ 2) ≤
    ENNReal.ofReal (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength))
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.lintegral_slope_le`

The slope has a finite integral over space.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_slope_le (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
        |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η (PhyslibColdAtoms.DiluteGas.eucl x)| ≤
    ENNReal.ofReal
      (4 / 3 * Real.pi * (PhyslibColdAtoms.DiluteGas.trialRange S η + 1) ^ 3 +
        4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength))
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
