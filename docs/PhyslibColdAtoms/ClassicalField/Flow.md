# Motion without divergence keeps volumes (Liouville's theorem)

Module `PhyslibColdAtoms.ClassicalField.Flow`, source [`PhyslibColdAtoms/ClassicalField/Flow.lean`](../../../PhyslibColdAtoms/ClassicalField/Flow.lean).

## Overview

Let `X` be a continuously differentiable vector field on a finite-dimensional space, with `div X = 0`, and
let some quantity `ρ` with bounded sublevel sets be conserved along `X`. For the classical field `ρ` is the
number of atoms. Then every initial state has exactly one solution of `dx/dt = X(x)`, for all times, and
the motion keeps the volume of every set of states.

## Key results

* `IsFlow` : `Φ t x` is the state at time `t` that started from `x`.
* `exists_flow_of_compact` : a field that vanishes far out has a flow.
* `measurePreserving_of_compact` : without divergence, that flow keeps volumes.
* `exists_flow` : both for a field with a conserved quantity as above.

## The proof

For a short time `h` the flow differs from `x + hX(x)` by `O(h²)`, and the volume factor of `x + hX(x)` is
`det(1 + hX'(x)) = 1 + h div X + o(h)`. So the integral of any Lipschitz function changes by `o(h)`, and `n`
steps of length `t/n` change it by `n o(1/n) → 0`. This needs no derivative of the flow with respect to its
initial point, for which Mathlib has no theorem yet.

### `PhyslibColdAtoms.ClassicalField.IsFlow`

`Φ t x` solves `dx/dt = X(x)` and starts from `x`.

```lean
structure PhyslibColdAtoms.ClassicalField.IsFlow.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : E → E) (Φ : ℝ → E → E) : Prop
```

Definition:

```lean
structure IsFlow (X : E → E) (Φ : ℝ → E → E) : Prop where
  zero : ∀ x, Φ 0 x = x
  deriv : ∀ x t, HasDerivAt (fun t => Φ t x) (X (Φ t x)) t
```

## A. Uniqueness

### `PhyslibColdAtoms.ClassicalField.IsFlow.eq`

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal}
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : LipschitzWith K X) {α : ℝ → E}
  (hα : ∀ (t : ℝ), HasDerivAt α (X (α t)) t) (t : ℝ) : α t = Φ t (α 0)
```

Hypotheses:

- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : LipschitzWith K X`
- `hα : ∀ (t : ℝ), HasDerivAt α (X (α t)) t`

### `PhyslibColdAtoms.ClassicalField.IsFlow.add`

Moving for `s` and then for `t` is moving for `s + t`.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal}
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : LipschitzWith K X) (s t : ℝ) (x : E) :
  Φ (s + t) x = Φ t (Φ s x)
```

Hypotheses:

- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : LipschitzWith K X`

### `PhyslibColdAtoms.ClassicalField.IsFlow.neg`

The motion backwards in time.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.neg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) :
  PhyslibColdAtoms.ClassicalField.IsFlow (fun x => -X x) fun t => Φ (-t)
```

Hypotheses:

- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`

### `PhyslibColdAtoms.ClassicalField.IsFlow.fixed`

A state where the field vanishes stays there.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.fixed.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal}
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : LipschitzWith K X) {x : E} (hx : X x = 0)
  (t : ℝ) : Φ t x = x
```

Hypotheses:

- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : LipschitzWith K X`
- `hx : X x = 0`

### `PhyslibColdAtoms.ClassicalField.IsFlow.lipschitz`

Two states move apart at most exponentially.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.lipschitz.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal}
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : LipschitzWith K X) {t : ℝ} (ht : 0 ≤ t)
  (x y : E) : ‖Φ t x - Φ t y‖ ≤ ‖x - y‖ * Real.exp (↑K * t)
```

Hypotheses:

- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : LipschitzWith K X`
- `ht : 0 ≤ t`

## B. Existence for a field that vanishes far out

### `PhyslibColdAtoms.ClassicalField.exists_flow_of_bounded`

```lean
theorem PhyslibColdAtoms.ClassicalField.exists_flow_of_bounded.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {K : NNReal} [CompleteSpace E] (hX : LipschitzWith K X) {L : NNReal}
  (hL : ∀ (x : E), ‖X x‖ ≤ ↑L) : ∃ Φ, PhyslibColdAtoms.ClassicalField.IsFlow X Φ
```

Hypotheses:

- `[CompleteSpace E]`
- `hX : LipschitzWith K X`
- `hL : ∀ (x : E), ‖X x‖ ≤ ↑L`

### `PhyslibColdAtoms.ClassicalField.exists_flow_of_compact`

A continuously differentiable field that vanishes far out has a flow.

```lean
theorem PhyslibColdAtoms.ClassicalField.exists_flow_of_compact.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} [FiniteDimensional ℝ E] (hX : ContDiff ℝ 1 X)
  (hc : HasCompactSupport X) :
  (∃ K, LipschitzWith K X) ∧ ∃ Φ, PhyslibColdAtoms.ClassicalField.IsFlow X Φ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hX : ContDiff ℝ 1 X`
- `hc : HasCompactSupport X`

## C. The volume factor of a short step

### `PhyslibColdAtoms.ClassicalField.contDiff_det`

```lean
theorem PhyslibColdAtoms.ClassicalField.contDiff_det.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] : ContDiff ℝ 1 fun A => A.det
```

Hypotheses:

- `[FiniteDimensional ℝ E]`

### `PhyslibColdAtoms.ClassicalField.hasDerivAt_det`

```lean
theorem PhyslibColdAtoms.ClassicalField.hasDerivAt_det.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
  HasDerivAt (fun r => (1 + r • A).det) ((LinearMap.trace ℝ E) ↑A) 0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`

### `PhyslibColdAtoms.ClassicalField.det_near_one`

`|det(1 + hA) - 1| ≤ εh` for small `h`, uniformly for bounded `A` with trace zero.

```lean
theorem PhyslibColdAtoms.ClassicalField.det_near_one.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∃ «δ» > 0,
    ∀ (h : ℝ),
      0 ≤ h →
        h ≤ «δ» →
          ∀ (A : E →L[ℝ] E), ‖A‖ ≤ C → (LinearMap.trace ℝ E) ↑A = 0 → |(1 + h • A).det - 1| ≤ ε * h
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hε : 0 < ε`

## D. Volumes

### `PhyslibColdAtoms.ClassicalField.IsFlow.near`

For a short time the flow is close to `x + hX(x)`.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.near.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal}
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : LipschitzWith K X) {L : ℝ}
  (hL : ∀ (x : E), ‖X x‖ ≤ L) {h : ℝ} (h0 : 0 ≤ h) (x : E) :
  ‖Φ h x - (x + h • X x)‖ ≤ ↑K * L * h * h
```

Hypotheses:

- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : LipschitzWith K X`
- `hL : ∀ (x : E), ‖X x‖ ≤ L`
- `h0 : 0 ≤ h`

### `PhyslibColdAtoms.ClassicalField.step_bijective`

A short step `x + hX(x)` is one-to-one and reaches every state.

```lean
theorem PhyslibColdAtoms.ClassicalField.step_bijective.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {K : NNReal} [FiniteDimensional ℝ E] (hX : LipschitzWith K X)
  {h : ℝ} (h0 : 0 ≤ h) (h1 : h * ↑K ≤ 1 / 2) : Function.Bijective fun x => x + h • X x
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hX : LipschitzWith K X`
- `h0 : 0 ≤ h`
- `h1 : h * ↑K ≤ 1 / 2`

### `PhyslibColdAtoms.ClassicalField.IsFlow.short_step`

**One short step** changes the integral of a Lipschitz function by at most `εh`.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.short_step.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : ContDiff ℝ 1 X) (hK : LipschitzWith K X)
  (hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0) {R : ℝ}
  (hsupp : tsupport X ⊆ Metric.closedBall 0 R) (Λ m : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∃ «δ» > 0,
    ∀ (h : ℝ),
      0 ≤ h →
        h ≤ «δ» →
          ∀ (g : E → ℝ),
            (∀ (x y : E), |g x - g y| ≤ Λ * ‖x - y‖) →
              (∀ (x : E), |g x| ≤ m) →
                (∀ x ∉ Metric.closedBall 0 R, g x = 0) →
                  |∫ (x : E), g (Φ h x) ∂μ - ∫ (x : E), g x ∂μ| ≤ ε * h
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : ContDiff ℝ 1 X`
- `hK : LipschitzWith K X`
- `hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0`
- `hsupp : tsupport X ⊆ Metric.closedBall 0 R`
- `hε : 0 < ε`

### `PhyslibColdAtoms.ClassicalField.IsFlow.integral_comp`

The flow keeps the integral of Lipschitz functions that vanish far out.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.integral_comp.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} {K : NNReal} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : ContDiff ℝ 1 X) (hK : LipschitzWith K X)
  (hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0) {R : ℝ}
  (hsupp : tsupport X ⊆ Metric.closedBall 0 R) {Λ m : ℝ} (hΛ : 0 ≤ Λ) {f : E → ℝ}
  (hf : ∀ (x y : E), |f x - f y| ≤ Λ * ‖x - y‖) (hm : ∀ (x : E), |f x| ≤ m)
  (hf0 : ∀ x ∉ Metric.closedBall 0 R, f x = 0) {t : ℝ} (ht : 0 ≤ t) :
  ∫ (x : E), f (Φ t x) ∂μ = ∫ (x : E), f x ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : ContDiff ℝ 1 X`
- `hK : LipschitzWith K X`
- `hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0`
- `hsupp : tsupport X ⊆ Metric.closedBall 0 R`
- `hΛ : 0 ≤ Λ`
- `hf : ∀ (x y : E), |f x - f y| ≤ Λ * ‖x - y‖`
- `hm : ∀ (x : E), |f x| ≤ m`
- `hf0 : ∀ x ∉ Metric.closedBall 0 R, f x = 0`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.ClassicalField.IsFlow.measurePreserving_of_nonneg`

**Liouville's theorem** for a field that vanishes far out: the flow keeps the volume of every set.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.measurePreserving_of_nonneg.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
  (hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0) {t : ℝ} (ht : 0 ≤ t) :
  MeasureTheory.MeasurePreserving (Φ t) μ μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : ContDiff ℝ 1 X`
- `hc : HasCompactSupport X`
- `hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.ClassicalField.IsFlow.measurePreserving_of_compact`

```lean
theorem PhyslibColdAtoms.ClassicalField.IsFlow.measurePreserving_of_compact.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → E} {Φ : ℝ → E → E} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
  (hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0) (t : ℝ) :
  MeasureTheory.MeasurePreserving (Φ t) μ μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hΦ : PhyslibColdAtoms.ClassicalField.IsFlow X Φ`
- `hX : ContDiff ℝ 1 X`
- `hc : HasCompactSupport X`
- `hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0`

## E. A field with a conserved quantity

### `PhyslibColdAtoms.ClassicalField.exists_flow`

**Existence, uniqueness and Liouville's theorem.** Let `X` be smooth without divergence, and let it
conserve a smooth `ρ` whose sublevel sets are bounded. Then the equation `dx/dt = X(x)` has a solution for
all times from every initial state, no other solution exists, `ρ` is conserved, and the motion keeps the
volume of every set of states.

```lean
theorem PhyslibColdAtoms.ClassicalField.exists_flow.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hX : ContDiff ℝ 1 X)
  (hρ : ContDiff ℝ 1 ρ) (hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0)
  (hcons : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along X ρ x = 0)
  (hb : ∀ (r : ℝ), Bornology.IsBounded {x | ρ x ≤ r}) :
  ∃ Φ,
    PhyslibColdAtoms.ClassicalField.IsFlow X Φ ∧
      (∀ (t : ℝ) (x : E), ρ (Φ t x) = ρ x) ∧
        (∀ (t : ℝ), MeasureTheory.MeasurePreserving (Φ t) μ μ) ∧
          ∀ (α : ℝ → E), (∀ (t : ℝ), HasDerivAt α (X (α t)) t) → ∀ (t : ℝ), α t = Φ t (α 0)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hX : ContDiff ℝ 1 X`
- `hρ : ContDiff ℝ 1 ρ`
- `hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0`
- `hcons : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along X ρ x = 0`
- `hb : ∀ (r : ℝ), Bornology.IsBounded {x | ρ x ≤ r}`
