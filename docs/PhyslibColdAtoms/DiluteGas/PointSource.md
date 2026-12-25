# The wave of a point source, rounded off at the source and cut off far away

Module `PhyslibColdAtoms.DiluteGas.PointSource`, source [`PhyslibColdAtoms/DiluteGas/PointSource.lean`](../../../PhyslibColdAtoms/DiluteGas/PointSource.lean).

## Overview

The function `1/|x|` satisfies `-Δ(1/|x|) = 4πδ`. Here it is rounded off within a distance `ε` of the source, by a
polynomial in `|x|²`, and it is cut off at `|x|² = 2`. The result is a test function. Its `-Δ` is a small ball of
total weight one within `ε` of the source, plus a smooth rest that does not depend on `ε`.

## Key results

* `lapR_source` : **`-Δ(source) = ball + rest`.**
* `source_le`, `slope_source_le` : bounds by `1/|x|` and `1/|x|²` that do not depend on `ε`.
* `integrable_inv_sq` : `1/|x|²` is integrable near the source.

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed. (2001), chapter 6.

## A. The rounded function

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_glue`

Two functions that meet with the same slope.

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_glue {f g f' g' : ℝ → ℝ} {b : ℝ}
  (hf : ∀ s ≤ b, HasDerivAt f (f' s) s) (hg : ∀ (s : ℝ), b ≤ s → HasDerivAt g (g' s) s)
  (h0 : f b = g b) (h1 : f' b = g' b) (s : ℝ) :
  HasDerivAt (fun s => if s ≤ b then f s else g s) (if s ≤ b then f' s else g' s) s
```

Hypotheses:

- `hf : ∀ s ≤ b, HasDerivAt f (f' s) s`
- `hg : ∀ (s : ℝ), b ≤ s → HasDerivAt g (g' s) s`
- `h0 : f b = g b`
- `h1 : f' b = g' b`

### `PhyslibColdAtoms.DiluteGas.rnd`

`1/√s`, rounded off for `s ≤ 1`.

```lean
def PhyslibColdAtoms.DiluteGas.rnd (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rnd (s : ℝ) : ℝ := if s ≤ 1 then (15 - 10 * s + 3 * s ^ 2) / 8 else (√s)⁻¹
```

### `PhyslibColdAtoms.DiluteGas.rnd'`

The slope of `rnd`.

```lean
def PhyslibColdAtoms.DiluteGas.rnd' (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rnd' (s : ℝ) : ℝ := if s ≤ 1 then (-10 + 6 * s) / 8 else -((√s)⁻¹ / (2 * s))
```

### `PhyslibColdAtoms.DiluteGas.rnd''`

The second derivative of `rnd`.

```lean
def PhyslibColdAtoms.DiluteGas.rnd'' (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rnd'' (s : ℝ) : ℝ := if s ≤ 1 then 3 / 4 else 3 * (√s)⁻¹ / (4 * s ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_inv_sqrt`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_inv_sqrt {s : ℝ} (hs : 0 < s) :
  HasDerivAt (fun s => (√s)⁻¹) (-((√s)⁻¹ / (2 * s))) s
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_rnd`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_rnd (s : ℝ) :
  HasDerivAt PhyslibColdAtoms.DiluteGas.rnd (PhyslibColdAtoms.DiluteGas.rnd' s) s
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_rnd'`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_rnd' (s : ℝ) :
  HasDerivAt PhyslibColdAtoms.DiluteGas.rnd' (PhyslibColdAtoms.DiluteGas.rnd'' s) s
```

### `PhyslibColdAtoms.DiluteGas.continuous_rnd''`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_rnd'' : Continuous PhyslibColdAtoms.DiluteGas.rnd''
```

### `PhyslibColdAtoms.DiluteGas.rnd_lap`

The Laplacian of `rnd |x|²`: a small ball.

```lean
theorem PhyslibColdAtoms.DiluteGas.rnd_lap (s : ℝ) :
  6 * PhyslibColdAtoms.DiluteGas.rnd' s + 4 * s * PhyslibColdAtoms.DiluteGas.rnd'' s =
    -(15 / 2 * max (1 - s) 0)
```

### `PhyslibColdAtoms.DiluteGas.contDiff_two_of_deriv`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_two_of_deriv {f f' f'' : ℝ → ℝ}
  (h1 : ∀ (s : ℝ), HasDerivAt f (f' s) s) (h2 : ∀ (s : ℝ), HasDerivAt f' (f'' s) s)
  (h3 : Continuous f'') : ContDiff ℝ 2 f
```

Hypotheses:

- `h1 : ∀ (s : ℝ), HasDerivAt f (f' s) s`
- `h2 : ∀ (s : ℝ), HasDerivAt f' (f'' s) s`
- `h3 : Continuous f''`

### `PhyslibColdAtoms.DiluteGas.inv_sqrt_ge_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.inv_sqrt_ge_one {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) : 1 ≤ (√s)⁻¹
```

Hypotheses:

- `hs : 0 < s`
- `h1 : s ≤ 1`

### `PhyslibColdAtoms.DiluteGas.rnd_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.rnd_nonneg (s : ℝ) : 0 ≤ PhyslibColdAtoms.DiluteGas.rnd s
```

### `PhyslibColdAtoms.DiluteGas.rnd_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.rnd_le {s : ℝ} (hs : 0 < s) :
  PhyslibColdAtoms.DiluteGas.rnd s ≤ 2 * (√s)⁻¹
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.DiluteGas.abs_rnd'_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_rnd'_le {s : ℝ} (hs : 0 < s) :
  |PhyslibColdAtoms.DiluteGas.rnd' s| ≤ 2 * ((√s)⁻¹ / s)
```

Hypotheses:

- `hs : 0 < s`

## B. The rounded function at the scale `ε`, and the cut-off

### `PhyslibColdAtoms.DiluteGas.rndAt`

`1/√s`, rounded off for `s ≤ ε²`.

```lean
def PhyslibColdAtoms.DiluteGas.rndAt (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rndAt (ε s : ℝ) : ℝ := ε⁻¹ * rnd (s / ε ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.rndAt'`

The slope of `rndAt`.

```lean
def PhyslibColdAtoms.DiluteGas.rndAt' (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rndAt' (ε s : ℝ) : ℝ := (ε ^ 3)⁻¹ * rnd' (s / ε ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.rndAt''`

The second derivative of `rndAt`.

```lean
def PhyslibColdAtoms.DiluteGas.rndAt'' (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def rndAt'' (ε s : ℝ) : ℝ := (ε ^ 5)⁻¹ * rnd'' (s / ε ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_rndAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_rndAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.DiluteGas.rndAt ε) (PhyslibColdAtoms.DiluteGas.rndAt' ε s) s
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_rndAt'`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_rndAt' {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.DiluteGas.rndAt' ε) (PhyslibColdAtoms.DiluteGas.rndAt'' ε s) s
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.continuous_rndAt''`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_rndAt'' {ε : ℝ} :
  Continuous (PhyslibColdAtoms.DiluteGas.rndAt'' ε)
```

### `PhyslibColdAtoms.DiluteGas.sqrt_div_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.sqrt_div_sq {ε : ℝ} (hε : 0 < ε) (s : ℝ) : (√(s / ε ^ 2))⁻¹ = ε * (√s)⁻¹
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.rndAt_eq`

Away from the source, nothing is rounded off.

```lean
theorem PhyslibColdAtoms.DiluteGas.rndAt_eq {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : ε ^ 2 ≤ s) :
  PhyslibColdAtoms.DiluteGas.rndAt ε s = (√s)⁻¹ ∧
    PhyslibColdAtoms.DiluteGas.rndAt' ε s = -((√s)⁻¹ / (2 * s))
```

Hypotheses:

- `hε : 0 < ε`
- `hs : ε ^ 2 ≤ s`

### `PhyslibColdAtoms.DiluteGas.rndAt_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.rndAt_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  0 ≤ PhyslibColdAtoms.DiluteGas.rndAt ε s
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.rndAt_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.rndAt_le {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 < s) :
  PhyslibColdAtoms.DiluteGas.rndAt ε s ≤ 2 * (√s)⁻¹
```

Hypotheses:

- `hε : 0 < ε`
- `hs : 0 < s`

### `PhyslibColdAtoms.DiluteGas.abs_rndAt'_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_rndAt'_le {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 < s) :
  |PhyslibColdAtoms.DiluteGas.rndAt' ε s| ≤ 2 * ((√s)⁻¹ / s)
```

Hypotheses:

- `hε : 0 < ε`
- `hs : 0 < s`

### `PhyslibColdAtoms.DiluteGas.rndAt_lap`

```lean
theorem PhyslibColdAtoms.DiluteGas.rndAt_lap {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  6 * PhyslibColdAtoms.DiluteGas.rndAt' ε s + 4 * s * PhyslibColdAtoms.DiluteGas.rndAt'' ε s =
    -((ε ^ 3)⁻¹ * (15 / 2 * max (1 - s / ε ^ 2) 0))
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.cutAt`

The cut-off as a function of `s = |x|²`: one for `s ≤ 1`, zero for `s ≥ 2`.

```lean
def PhyslibColdAtoms.DiluteGas.cutAt (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cutAt (s : ℝ) : ℝ := Real.smoothTransition (2 - s)
```

### `PhyslibColdAtoms.DiluteGas.contDiff_cutAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_cutAt {n : ℕ∞} :
  ContDiff ℝ (↑n) PhyslibColdAtoms.DiluteGas.cutAt
```

### `PhyslibColdAtoms.DiluteGas.cutAt_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutAt_nonneg (s : ℝ) : 0 ≤ PhyslibColdAtoms.DiluteGas.cutAt s
```

### `PhyslibColdAtoms.DiluteGas.cutAt_le_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutAt_le_one (s : ℝ) : PhyslibColdAtoms.DiluteGas.cutAt s ≤ 1
```

### `PhyslibColdAtoms.DiluteGas.cutAt_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutAt_one {s : ℝ} (hs : s ≤ 1) : PhyslibColdAtoms.DiluteGas.cutAt s = 1
```

Hypotheses:

- `hs : s ≤ 1`

### `PhyslibColdAtoms.DiluteGas.cutAt_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutAt_zero {s : ℝ} (hs : 2 ≤ s) : PhyslibColdAtoms.DiluteGas.cutAt s = 0
```

Hypotheses:

- `hs : 2 ≤ s`

### `PhyslibColdAtoms.DiluteGas.contDiff_deriv_cutAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_deriv_cutAt {n : ℕ∞} :
  ContDiff ℝ (↑n) (deriv PhyslibColdAtoms.DiluteGas.cutAt)
```

### `PhyslibColdAtoms.DiluteGas.contDiff_deriv2_cutAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_deriv2_cutAt {n : ℕ∞} :
  ContDiff ℝ (↑n) (deriv (deriv PhyslibColdAtoms.DiluteGas.cutAt))
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_cutAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_cutAt (s : ℝ) :
  HasDerivAt PhyslibColdAtoms.DiluteGas.cutAt (deriv PhyslibColdAtoms.DiluteGas.cutAt s) s
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_deriv_cutAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_deriv_cutAt (s : ℝ) :
  HasDerivAt (deriv PhyslibColdAtoms.DiluteGas.cutAt)
    (deriv (deriv PhyslibColdAtoms.DiluteGas.cutAt) s) s
```

### `PhyslibColdAtoms.DiluteGas.deriv_cutAt_eq_zero`

The derivatives of the cut-off vanish near the source and far away.

```lean
theorem PhyslibColdAtoms.DiluteGas.deriv_cutAt_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) :
  deriv PhyslibColdAtoms.DiluteGas.cutAt s = 0 ∧
    deriv (deriv PhyslibColdAtoms.DiluteGas.cutAt) s = 0
```

Hypotheses:

- `hs : s < 1 ∨ 2 < s`

### `PhyslibColdAtoms.DiluteGas.exists_deriv_cutAt_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_deriv_cutAt_le :
  ∃ Z, 0 ≤ Z ∧ ∀ (s : ℝ), |deriv PhyslibColdAtoms.DiluteGas.cutAt s| ≤ Z
```

## C. The source in space

### `PhyslibColdAtoms.DiluteGas.ballWeight`

The weight of the small ball.

```lean
def PhyslibColdAtoms.DiluteGas.ballWeight (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def ballWeight (x : Pos 3) : ℝ := 15 / 2 * max (1 - sqDist x) 0
```

### `PhyslibColdAtoms.DiluteGas.continuous_ballWeight`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_ballWeight : Continuous PhyslibColdAtoms.DiluteGas.ballWeight
```

### `PhyslibColdAtoms.DiluteGas.ballWeight_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.ballWeight_nonneg (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.ballWeight x
```

### `PhyslibColdAtoms.DiluteGas.norm_sq_le_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_sq_le_sqDist (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ‖x‖ ^ 2 ≤ PhyslibColdAtoms.DiluteGas.sqDist x
```

### `PhyslibColdAtoms.DiluteGas.abs_apply_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_apply_le (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  |x a| ≤ √(PhyslibColdAtoms.DiluteGas.sqDist x)
```

### `PhyslibColdAtoms.DiluteGas.sqDist_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.sqDist_pos {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : x ≠ 0) :
  0 < PhyslibColdAtoms.DiluteGas.sqDist x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.DiluteGas.compactSupport_of_sqDist`

A function of `|x|²` that vanishes for `|x|² > 2` has compact support.

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_of_sqDist {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 2 < PhyslibColdAtoms.DiluteGas.sqDist x → f x = 0) :
  HasCompactSupport f
```

Hypotheses:

- `h : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 2 < PhyslibColdAtoms.DiluteGas.sqDist x → f x = 0`

### `PhyslibColdAtoms.DiluteGas.compactSupport_ballWeight`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_ballWeight :
  HasCompactSupport PhyslibColdAtoms.DiluteGas.ballWeight
```

### `PhyslibColdAtoms.DiluteGas.sourceMass`

The total weight of the ball; its value is `4π`, which is not needed.

```lean
def PhyslibColdAtoms.DiluteGas.sourceMass : ℝ
```

Definition:

```lean
noncomputable def sourceMass : ℝ := ∫ x, ballWeight x
```

### `PhyslibColdAtoms.DiluteGas.sourceMass_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.sourceMass_pos : 0 < PhyslibColdAtoms.DiluteGas.sourceMass
```

### `PhyslibColdAtoms.DiluteGas.source`

The wave of a point source, rounded off within `ε` and cut off.

```lean
def PhyslibColdAtoms.DiluteGas.source (ε : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def source (ε : ℝ) (x : Pos 3) : ℝ := sourceMass⁻¹ * (cutAt (sqDist x) * rndAt ε (sqDist x))
```

### `PhyslibColdAtoms.DiluteGas.smallBall`

The small ball of weight one.

```lean
def PhyslibColdAtoms.DiluteGas.smallBall (ε : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def smallBall (ε : ℝ) (x : Pos 3) : ℝ :=
  sourceMass⁻¹ * ((ε ^ 3)⁻¹ * (15 / 2 * max (1 - sqDist x / ε ^ 2) 0))
```

### `PhyslibColdAtoms.DiluteGas.restAt`

What the cut-off leaves, as a function of `s = |x|²`.

```lean
def PhyslibColdAtoms.DiluteGas.restAt (s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def restAt (s : ℝ) : ℝ :=
  -(sourceMass⁻¹ * ((√s)⁻¹ * (2 * deriv cutAt s + 4 * s * deriv (deriv cutAt) s)))
```

### `PhyslibColdAtoms.DiluteGas.rest`

What the cut-off leaves.

```lean
def PhyslibColdAtoms.DiluteGas.rest (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def rest (x : Pos 3) : ℝ := restAt (sqDist x)
```

### `PhyslibColdAtoms.DiluteGas.sourceSlope`

The slope of the source, as a function of `s = |x|²`.

```lean
def PhyslibColdAtoms.DiluteGas.sourceSlope (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sourceSlope (ε s : ℝ) : ℝ := sourceMass⁻¹ * (deriv cutAt s * rndAt ε s + cutAt s * rndAt' ε s)
```

### `PhyslibColdAtoms.DiluteGas.sourceCurv`

The second derivative of the source, as a function of `s = |x|²`.

```lean
def PhyslibColdAtoms.DiluteGas.sourceCurv (ε s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sourceCurv (ε s : ℝ) : ℝ := sourceMass⁻¹ *
  (deriv (deriv cutAt) s * rndAt ε s + 2 * (deriv cutAt s * rndAt' ε s) + cutAt s * rndAt'' ε s)
```

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_source`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_source {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  HasDerivAt
    (fun s =>
      PhyslibColdAtoms.DiluteGas.sourceMass⁻¹ *
        (PhyslibColdAtoms.DiluteGas.cutAt s * PhyslibColdAtoms.DiluteGas.rndAt ε s))
    (PhyslibColdAtoms.DiluteGas.sourceSlope ε s) s
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_sourceSlope`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_sourceSlope {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
  HasDerivAt (PhyslibColdAtoms.DiluteGas.sourceSlope ε) (PhyslibColdAtoms.DiluteGas.sourceCurv ε s)
    s
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.continuous_rndAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_rndAt {ε : ℝ} (hε : 0 < ε) :
  Continuous (PhyslibColdAtoms.DiluteGas.rndAt ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.continuous_rndAt'`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_rndAt' {ε : ℝ} (hε : 0 < ε) :
  Continuous (PhyslibColdAtoms.DiluteGas.rndAt' ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.continuous_sourceCurv`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_sourceCurv {ε : ℝ} (hε : 0 < ε) :
  Continuous (PhyslibColdAtoms.DiluteGas.sourceCurv ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.isTest_source`

```lean
theorem PhyslibColdAtoms.DiluteGas.isTest_source {ε : ℝ} (hε : 0 < ε) :
  PhyslibColdAtoms.DiluteGas.IsTest (PhyslibColdAtoms.DiluteGas.source ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.lapR_source`

**The source solves `-Δ(source) = ball + rest`**, with a rest that does not depend on `ε`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_source {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
  (y x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.lapR (fun x => PhyslibColdAtoms.DiluteGas.source ε (x - y)) x =
    -(PhyslibColdAtoms.DiluteGas.smallBall ε (x - y) + PhyslibColdAtoms.DiluteGas.rest (x - y))
```

Hypotheses:

- `hε : 0 < ε`
- `h1 : ε ≤ 1`

### `PhyslibColdAtoms.DiluteGas.contDiff_restAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_restAt : ContDiff ℝ 2 PhyslibColdAtoms.DiluteGas.restAt
```

### `PhyslibColdAtoms.DiluteGas.isTest_rest`

```lean
theorem PhyslibColdAtoms.DiluteGas.isTest_rest :
  PhyslibColdAtoms.DiluteGas.IsTest PhyslibColdAtoms.DiluteGas.rest
```

## D. The small ball

### `PhyslibColdAtoms.DiluteGas.smallBall_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.smallBall_eq {ε : ℝ} (hε : 0 < ε)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.smallBall ε x =
    PhyslibColdAtoms.DiluteGas.sourceMass⁻¹ *
      ((ε ^ 3)⁻¹ * PhyslibColdAtoms.DiluteGas.ballWeight (ε⁻¹ • x))
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.continuous_smallBall`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_smallBall {ε : ℝ} (hε : 0 < ε) :
  Continuous (PhyslibColdAtoms.DiluteGas.smallBall ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.smallBall_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.smallBall_nonneg {ε : ℝ} (hε : 0 < ε)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.smallBall ε x
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.smallBall_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.smallBall_le {ε : ℝ} (hε : 0 < ε)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.smallBall ε x ≤
    PhyslibColdAtoms.DiluteGas.sourceMass⁻¹ * ((ε ^ 3)⁻¹ * (15 / 2))
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.smallBall_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.smallBall_eq_zero {ε : ℝ} (hε : 0 < ε)
  {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : ε < ‖x‖) :
  PhyslibColdAtoms.DiluteGas.smallBall ε x = 0
```

Hypotheses:

- `hε : 0 < ε`
- `hx : ε < ‖x‖`

### `PhyslibColdAtoms.DiluteGas.compactSupport_smallBall`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_smallBall {ε : ℝ} (hε : 0 < ε) :
  HasCompactSupport (PhyslibColdAtoms.DiluteGas.smallBall ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.integral_smallBall`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_smallBall {ε : ℝ} (hε : 0 < ε) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.smallBall ε x = 1
```

Hypotheses:

- `hε : 0 < ε`

## E. Bounds near the source

### `PhyslibColdAtoms.DiluteGas.invSq`

`1/|x|²` within the cut-off.

```lean
def PhyslibColdAtoms.DiluteGas.invSq (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def invSq (x : Pos 3) : ℝ := if sqDist x ≤ 2 then (sqDist x)⁻¹ else 0
```

### `PhyslibColdAtoms.DiluteGas.invSq_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.invSq_nonneg (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.invSq x
```

### `PhyslibColdAtoms.DiluteGas.measurable_invSq`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_invSq : Measurable PhyslibColdAtoms.DiluteGas.invSq
```

### `PhyslibColdAtoms.DiluteGas.integrable_invSq`

`1/|x|²` is integrable near the source.

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_invSq :
  MeasureTheory.Integrable PhyslibColdAtoms.DiluteGas.invSq MeasureTheory.volume
```

### `PhyslibColdAtoms.DiluteGas.source₀`

The wave of the point source itself, cut off.

```lean
def PhyslibColdAtoms.DiluteGas.source₀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def source₀ (x : Pos 3) : ℝ := sourceMass⁻¹ * (cutAt (sqDist x) * (√(sqDist x))⁻¹)
```

### `PhyslibColdAtoms.DiluteGas.slope₀`

The slope of the wave of the point source itself.

```lean
def PhyslibColdAtoms.DiluteGas.slope₀ (a : Fin 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def slope₀ (a : Fin 3) (x : Pos 3) : ℝ := 2 * x a * (sourceMass⁻¹ *
  (deriv cutAt (sqDist x) * (√(sqDist x))⁻¹ + cutAt (sqDist x) * -((√(sqDist x))⁻¹ / (2 * sqDist x))))
```

### `PhyslibColdAtoms.DiluteGas.fderiv_source`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_source {ε : ℝ} (hε : 0 < ε)
  (y x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  (fderiv ℝ (fun x => PhyslibColdAtoms.DiluteGas.source ε (x - y)) x) (Pi.single a 1) =
    2 * (x a - y a) *
      PhyslibColdAtoms.DiluteGas.sourceSlope ε (PhyslibColdAtoms.DiluteGas.sqDist (x - y))
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.source_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.source_nonneg {ε : ℝ} (hε : 0 < ε)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.source ε x
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.source_eq`

Away from the source, nothing is rounded off.

```lean
theorem PhyslibColdAtoms.DiluteGas.source_eq {ε : ℝ} (hε : 0 < ε) {x : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hx : ε ^ 2 ≤ PhyslibColdAtoms.DiluteGas.sqDist x) :
  PhyslibColdAtoms.DiluteGas.source ε x = PhyslibColdAtoms.DiluteGas.source₀ x ∧
    ∀ (a : Fin 3),
      2 * x a * PhyslibColdAtoms.DiluteGas.sourceSlope ε (PhyslibColdAtoms.DiluteGas.sqDist x) =
        PhyslibColdAtoms.DiluteGas.slope₀ a x
```

Hypotheses:

- `hε : 0 < ε`
- `hx : ε ^ 2 ≤ PhyslibColdAtoms.DiluteGas.sqDist x`

### `PhyslibColdAtoms.DiluteGas.exists_source_le`

**Bounds that do not depend on `ε`.**

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_source_le :
  ∃ C,
    0 ≤ C ∧
      ∀ ε > 0,
        ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
          x ≠ 0 →
            PhyslibColdAtoms.DiluteGas.source ε x ^ 2 ≤ C * PhyslibColdAtoms.DiluteGas.invSq x ∧
              PhyslibColdAtoms.DiluteGas.source ε x ≤ C * PhyslibColdAtoms.DiluteGas.invSq x ∧
                ∀ (a : Fin 3),
                  |2 * x a *
                        PhyslibColdAtoms.DiluteGas.sourceSlope ε
                          (PhyslibColdAtoms.DiluteGas.sqDist x)| ≤
                    C * PhyslibColdAtoms.DiluteGas.invSq x
```
