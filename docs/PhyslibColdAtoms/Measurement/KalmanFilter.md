# Following a fluctuating quantity through noisy pictures

Module `PhyslibColdAtoms.Measurement.KalmanFilter`, source [`PhyslibColdAtoms/Measurement/KalmanFilter.lean`](../../../PhyslibColdAtoms/Measurement/KalmanFilter.lean).

## Overview

A quantity `x₀, x₁, …` (say the amplitude of one density wave) changes from picture to picture as
`xₘ₊₁ = aₘ xₘ + ξₘ`, and each picture shows `yₘ = xₘ + wₘ`, with uncorrelated random `ξₘ` and `wₘ`.
The Kalman filter estimates `xₘ` from the pictures so far with a few numbers per step.

Random variables with mean zero and finite variance are vectors of a real inner product space, with
the covariance as inner product, for instance Mathlib's `Lp ℝ 2 P`. Nothing else about them is used,
so no distribution is assumed.

## Key results

* `Record.estimate_optimal` : no linear combination of the pictures so far comes closer to `xₘ`. Any
  other combination `z` has the larger mean square error `Pₘ + E(x̂ₘ - z)²`.
* `Record.norm_sub_estimate`, `Record.norm_sub_prediction` : the mean square errors after and before
  a picture are the filter's own numbers `Pₘ` and `Mₘ`.
* `settled_iff`, `Record.abs_errorBefore_sub_settled` : with constant coefficients and `a² < 1` the error
  settles to one value, the positive root of `M² + ((1 - a²)R - Q)M - QR = 0`, at least as fast as
  `a²ᵐ`, whatever was known at the start.

## References

* R. E. Kalman, *A new approach to linear filtering and prediction problems*, J. Basic Eng. **82**,
  35 (1960).

## A. The model

### `PhyslibColdAtoms.Measurement.Record`

A quantity `x` and its noisy pictures `y`. The change `ξ m` is uncorrelated with everything up to
picture `m`; the noise `w m` of a picture is uncorrelated with `x m` and the earlier pictures.

```lean
structure PhyslibColdAtoms.Measurement.Record.{u_2} (E : Type u_2) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] : Type u_2
```

Definition:

```lean
structure Record (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the quantity -/
  x : ℕ → E
  /-- the pictures -/
  y : ℕ → E
  /-- what is new in the quantity -/
  ξ : ℕ → E
  /-- noise of the pictures -/
  w : ℕ → E
  /-- share of the quantity that survives to the next picture -/
  a : ℕ → ℝ
  /-- variance of `ξ` -/
  Q : ℕ → ℝ
  /-- variance of `w` -/
  R : ℕ → ℝ
  x_succ : ∀ m, x (m + 1) = a m • x m + ξ m
  y_eq : ∀ m, y m = x m + w m
  norm_ξ : ∀ m, ‖ξ m‖ ^ 2 = Q m
  norm_w : ∀ m, ‖w m‖ ^ 2 = R m
  R_pos : ∀ m, 0 < R m
  ξ_x : ∀ m, inner ℝ (ξ m) (x m) = 0
  ξ_y : ∀ m, ∀ j ≤ m, inner ℝ (ξ m) (y j) = 0
  w_x : ∀ m, inner ℝ (w m) (x m) = 0
  w_y : ∀ m, ∀ j < m, inner ℝ (w m) (y j) = 0
```

## B. The filter

### `PhyslibColdAtoms.Measurement.errorAfter`

Mean square error after a picture with noise `R`, if it was `M` before.

```lean
def PhyslibColdAtoms.Measurement.errorAfter (R M : ℝ) : ℝ
```

Definition:

```lean
noncomputable def errorAfter (R M : ℝ) : ℝ := M * R / (M + R)
```

### `PhyslibColdAtoms.Measurement.Record.errorBefore`

Mean square error `Mₘ` just before picture `m`.

```lean
def PhyslibColdAtoms.Measurement.Record.errorBefore.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) : ℕ → ℝ
```

Definition:

```lean
noncomputable def errorBefore : ℕ → ℝ
  | 0 => ‖r.x 0‖ ^ 2
  | m + 1 => r.a m ^ 2 * errorAfter (r.R m) (errorBefore m) + r.Q m
```

### `PhyslibColdAtoms.Measurement.Record.gain`

Weight of picture `m`.

```lean
def PhyslibColdAtoms.Measurement.Record.gain.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) : ℝ
```

Definition:

```lean
noncomputable def gain (m : ℕ) : ℝ := r.errorBefore m / (r.errorBefore m + r.R m)
```

### `PhyslibColdAtoms.Measurement.Record.prediction`

Prediction of `x m` from the pictures before `m`.

```lean
def PhyslibColdAtoms.Measurement.Record.prediction.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) : ℕ → E
```

Definition:

```lean
noncomputable def prediction : ℕ → E
  | 0 => 0
  | m + 1 => r.a m • (prediction m + r.gain m • (r.y m - prediction m))
```

### `PhyslibColdAtoms.Measurement.Record.estimate`

Estimate of `x m` from the pictures up to `m`.

```lean
def PhyslibColdAtoms.Measurement.Record.estimate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) : E
```

Definition:

```lean
noncomputable def estimate (m : ℕ) : E := r.prediction m + r.gain m • (r.y m - r.prediction m)
```

### `PhyslibColdAtoms.Measurement.Record.errorBefore_nonneg`

```lean
theorem PhyslibColdAtoms.Measurement.Record.errorBefore_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) : 0 ≤ r.errorBefore m
```

### `PhyslibColdAtoms.Measurement.Record.before`

All linear combinations of the pictures before `m`.

```lean
def PhyslibColdAtoms.Measurement.Record.before.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) : Submodule ℝ E
```

Definition:

```lean
def before (m : ℕ) : Submodule ℝ E := Submodule.span ℝ (r.y '' {j | j < m})
```

### `PhyslibColdAtoms.Measurement.Record.upTo`

All linear combinations of the pictures up to `m`.

```lean
def PhyslibColdAtoms.Measurement.Record.upTo.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) : Submodule ℝ E
```

Definition:

```lean
def upTo (m : ℕ) : Submodule ℝ E := Submodule.span ℝ (r.y '' {j | j ≤ m})
```

### `PhyslibColdAtoms.Measurement.Record.before_le_upTo`

```lean
theorem PhyslibColdAtoms.Measurement.Record.before_le_upTo.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  r.before m ≤ r.upTo m
```

### `PhyslibColdAtoms.Measurement.Record.before_succ`

```lean
theorem PhyslibColdAtoms.Measurement.Record.before_succ.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  r.before (m + 1) = r.upTo m
```

### `PhyslibColdAtoms.Measurement.Record.y_mem_upTo`

```lean
theorem PhyslibColdAtoms.Measurement.Record.y_mem_upTo.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) : r.y m ∈ r.upTo m
```

### `PhyslibColdAtoms.Measurement.Record.prediction_mem`

```lean
theorem PhyslibColdAtoms.Measurement.Record.prediction_mem.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  r.prediction m ∈ r.before m
```

### `PhyslibColdAtoms.Measurement.Record.estimate_mem`

```lean
theorem PhyslibColdAtoms.Measurement.Record.estimate_mem.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  r.estimate m ∈ r.upTo m
```

### `PhyslibColdAtoms.Measurement.Record.inner_eq_zero_of_span`

What is uncorrelated with every picture is uncorrelated with every combination of them.

```lean
theorem PhyslibColdAtoms.Measurement.Record.inner_eq_zero_of_span.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} {u z : E}
  (h : ∀ v ∈ s, inner ℝ u v = 0) (hz : z ∈ Submodule.span ℝ s) : inner ℝ u z = 0
```

Hypotheses:

- `h : ∀ v ∈ s, inner ℝ u v = 0`
- `hz : z ∈ Submodule.span ℝ s`

### `PhyslibColdAtoms.Measurement.Record.w_before`

```lean
theorem PhyslibColdAtoms.Measurement.Record.w_before.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) {z : E}
  (hz : z ∈ r.before m) : inner ℝ (r.w m) z = 0
```

Hypotheses:

- `hz : z ∈ r.before m`

### `PhyslibColdAtoms.Measurement.Record.ξ_upTo`

```lean
theorem PhyslibColdAtoms.Measurement.Record.ξ_upTo.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) {z : E}
  (hz : z ∈ r.upTo m) : inner ℝ (r.ξ m) z = 0
```

Hypotheses:

- `hz : z ∈ r.upTo m`

### `PhyslibColdAtoms.Measurement.Record.step_estimate`

One picture: from the prediction's error to the estimate's.

```lean
theorem PhyslibColdAtoms.Measurement.Record.step_estimate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ)
  (h1 : ∀ z ∈ r.before m, inner ℝ (r.x m - r.prediction m) z = 0)
  (h2 : ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m) :
  (∀ z ∈ r.upTo m, inner ℝ (r.x m - r.estimate m) z = 0) ∧
    ‖r.x m - r.estimate m‖ ^ 2 = PhyslibColdAtoms.Measurement.errorAfter (r.R m) (r.errorBefore m)
```

Hypotheses:

- `h1 : ∀ z ∈ r.before m, inner ℝ (r.x m - r.prediction m) z = 0`
- `h2 : ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m`

### `PhyslibColdAtoms.Measurement.Record.prediction_spec`

The prediction's error is uncorrelated with the earlier pictures and has the size `Mₘ`.

```lean
theorem PhyslibColdAtoms.Measurement.Record.prediction_spec.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  (∀ z ∈ r.before m, inner ℝ (r.x m - r.prediction m) z = 0) ∧
    ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m
```

### `PhyslibColdAtoms.Measurement.Record.norm_sub_prediction`

Mean square error of the prediction.

```lean
theorem PhyslibColdAtoms.Measurement.Record.norm_sub_prediction.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  ‖r.x m - r.prediction m‖ ^ 2 = r.errorBefore m
```

### `PhyslibColdAtoms.Measurement.Record.norm_sub_estimate`

Mean square error of the estimate.

```lean
theorem PhyslibColdAtoms.Measurement.Record.norm_sub_estimate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) :
  ‖r.x m - r.estimate m‖ ^ 2 = PhyslibColdAtoms.Measurement.errorAfter (r.R m) (r.errorBefore m)
```

### `PhyslibColdAtoms.Measurement.Record.estimate_optimal`

**The filter is the best linear estimate**: any combination `z` of the pictures up to `m` has the
mean square error of the filter plus the square of its distance from the filter's estimate.

```lean
theorem PhyslibColdAtoms.Measurement.Record.estimate_optimal.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) {z : E}
  (hz : z ∈ r.upTo m) :
  ‖r.x m - z‖ ^ 2 =
    PhyslibColdAtoms.Measurement.errorAfter (r.R m) (r.errorBefore m) + ‖r.estimate m - z‖ ^ 2
```

Hypotheses:

- `hz : z ∈ r.upTo m`

### `PhyslibColdAtoms.Measurement.Record.estimate_le`

The same as an inequality.

```lean
theorem PhyslibColdAtoms.Measurement.Record.estimate_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E) (m : ℕ) {z : E}
  (hz : z ∈ r.upTo m) : ‖r.x m - r.estimate m‖ ≤ ‖r.x m - z‖
```

Hypotheses:

- `hz : z ∈ r.upTo m`

## C. Constant coefficients: the error settles

### `PhyslibColdAtoms.Measurement.nextError`

From the error before one picture to the error before the next.

```lean
def PhyslibColdAtoms.Measurement.nextError (ρ Q R M : ℝ) : ℝ
```

Definition:

```lean
noncomputable def nextError (ρ Q R M : ℝ) : ℝ := ρ * errorAfter R M + Q
```

### `PhyslibColdAtoms.Measurement.settled`

The error that repeats itself, with `ρ = a²`.

```lean
def PhyslibColdAtoms.Measurement.settled (ρ Q R : ℝ) : ℝ
```

Definition:

```lean
noncomputable def settled (ρ Q R : ℝ) : ℝ :=
  (Q - (1 - ρ) * R + √((Q - (1 - ρ) * R) ^ 2 + 4 * Q * R)) / 2
```

### `PhyslibColdAtoms.Measurement.settled_iff`

**The settled error** is the only positive one that repeats itself.

```lean
theorem PhyslibColdAtoms.Measurement.settled_iff {ρ Q R M : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hM : 0 < M) :
  PhyslibColdAtoms.Measurement.nextError ρ Q R M = M ↔
    M = PhyslibColdAtoms.Measurement.settled ρ Q R
```

Hypotheses:

- `hQ : 0 < Q`
- `hR : 0 < R`
- `hM : 0 < M`

### `PhyslibColdAtoms.Measurement.settled_pos`

```lean
theorem PhyslibColdAtoms.Measurement.settled_pos {ρ Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
  0 < PhyslibColdAtoms.Measurement.settled ρ Q R
```

Hypotheses:

- `hQ : 0 < Q`
- `hR : 0 < R`

### `PhyslibColdAtoms.Measurement.abs_nextError_sub_le`

Two filters that start with different errors agree better by at least the factor `ρ` per picture.

```lean
theorem PhyslibColdAtoms.Measurement.abs_nextError_sub_le {ρ Q R M M' : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R)
  (hM : 0 ≤ M) (hM' : 0 ≤ M') :
  |PhyslibColdAtoms.Measurement.nextError ρ Q R M -
        PhyslibColdAtoms.Measurement.nextError ρ Q R M'| ≤
    ρ * |M - M'|
```

Hypotheses:

- `hρ : 0 ≤ ρ`
- `hR : 0 < R`
- `hM : 0 ≤ M`
- `hM' : 0 ≤ M'`

### `PhyslibColdAtoms.Measurement.Record.abs_errorBefore_sub_settled`

**The error settles** at least as fast as `a²ᵐ`, whatever was known at the start.

```lean
theorem PhyslibColdAtoms.Measurement.Record.abs_errorBefore_sub_settled.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : PhyslibColdAtoms.Measurement.Record E)
  {a Q R : ℝ} (ha : ∀ (m : ℕ), r.a m = a) (hQ' : ∀ (m : ℕ), r.Q m = Q) (hR' : ∀ (m : ℕ), r.R m = R)
  (hQ : 0 < Q) (m : ℕ) :
  |r.errorBefore m - PhyslibColdAtoms.Measurement.settled (a ^ 2) Q R| ≤
    (a ^ 2) ^ m * |r.errorBefore 0 - PhyslibColdAtoms.Measurement.settled (a ^ 2) Q R|
```

Hypotheses:

- `ha : ∀ (m : ℕ), r.a m = a`
- `hQ' : ∀ (m : ℕ), r.Q m = Q`
- `hR' : ∀ (m : ℕ), r.R m = R`
- `hQ : 0 < Q`
