# The thermal state is reached exponentially fast

Module `PhyslibColdAtoms.ClassicalField.Gap`, source [`PhyslibColdAtoms/ClassicalField/Gap.lean`](../../../PhyslibColdAtoms/ClassicalField/Gap.lean).

## Overview

`FreeEnergy.lean` gives `d/dt ∫ (h - 1)² e^{-U} = -2 ∑ₖ Dₖ ∫ (Xₖh)² e^{-U}`. The distance to the thermal
state falls at a definite rate if the right-hand side controls the distance itself:

  `λ ∫ (f - ⟨f⟩)² e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}` with `λ > 0`, for every `f`.

This file proves such an inequality whenever some function `W ≥ 1` is driven down by damping and noise
outside a ball (a Lyapunov function). For the classical field the number of atoms does this, see
`ThermalField.lean`. The interaction may have any strength, and no convexity is needed, so a condensate is
allowed.

## Key results

* `ball_poincare` : on a ball, `∫ (f - c)² ≤ 2ⁿ(2R)² ∫ ‖f'‖²` for some constant `c`.
* `lyapunov_le` : `∫ f² (-ℒW/W) e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}`.
* `exists_gap` : the inequality above.
* `chiSq_decay` : `∫ (h - 1)² e^{-U}` falls at least like `e^{-2λt}`.
* `average_decay` : then every average approaches its thermal value at least like `e^{-λt}`.

## References

The argument is that of D. Bakry, F. Barthe, P. Cattiaux and A. Guillin, *A simple proof of the Poincaré
inequality for a large class of probability measures*, Electron. Commun. Probab. 13 (2008) 60.

## A. An inequality on a ball

### `PhyslibColdAtoms.ClassicalField.sq_integral_le`

```lean
theorem PhyslibColdAtoms.ClassicalField.sq_integral_le {u : ℝ → ℝ} (hu : Continuous u) :
  (∫ (t : ℝ) in 0..1, u t) ^ 2 ≤ ∫ (t : ℝ) in 0..1, u t ^ 2
```

Hypotheses:

- `hu : Continuous u`

### `PhyslibColdAtoms.ClassicalField.sq_sub_le`

The change of `f` between two points, from its derivative on the segment.

```lean
theorem PhyslibColdAtoms.ClassicalField.sq_sub_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x y : E) :
  (f y - f x) ^ 2 ≤ ‖y - x‖ ^ 2 * ∫ (t : ℝ) in 0..1, ‖fderiv ℝ f (x + t • (y - x))‖ ^ 2
```

Hypotheses:

- `hf : ContDiff ℝ 1 f`

### `PhyslibColdAtoms.ClassicalField.lintegral_shrink`

Shrinking a ball towards one of its points.

```lean
theorem PhyslibColdAtoms.ClassicalField.lintegral_shrink.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {G : E → ENNReal} (hG : Measurable G) (R : ℝ)
  {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {y : E}
  (hy : y ∈ Metric.closedBall 0 R) :
  ∫⁻ (x : E) in Metric.closedBall 0 R, G (a • x + b • y) ∂μ ≤
    ENNReal.ofReal (2 ^ Module.finrank ℝ E) * ∫⁻ (z : E) in Metric.closedBall 0 R, G z ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hG : Measurable G`
- `ha : 1 / 2 ≤ a`
- `hb : 0 ≤ b`
- `hab : a + b = 1`
- `hy : y ∈ Metric.closedBall 0 R`

### `PhyslibColdAtoms.ClassicalField.lintegral_segment`

Averaging a function over the points between `x` and `y`.

```lean
theorem PhyslibColdAtoms.ClassicalField.lintegral_segment.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {G : E → ENNReal} (hG : Measurable G) (R : ℝ)
  {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
  ∫⁻ (y : E) in Metric.closedBall 0 R,
      ∫⁻ (x : E) in Metric.closedBall 0 R, G (x + t • (y - x)) ∂μ ∂μ ≤
    (ENNReal.ofReal (2 ^ Module.finrank ℝ E) * ∫⁻ (z : E) in Metric.closedBall 0 R, G z ∂μ) *
      μ (Metric.closedBall 0 R)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hG : Measurable G`
- `h0 : 0 ≤ t`
- `h1 : t ≤ 1`

### `PhyslibColdAtoms.ClassicalField.lintegral_segments`

The same, also averaged over the position between `x` and `y`.

```lean
theorem PhyslibColdAtoms.ClassicalField.lintegral_segments.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {G : E → ENNReal} (hG : Measurable G) (R : ℝ) :
  ∫⁻ (y : E) in Metric.closedBall 0 R,
      ∫⁻ (x : E) in Metric.closedBall 0 R, ∫⁻ (t : ℝ) in Set.Ioc 0 1, G (x + t • (y - x)) ∂μ ∂μ ≤
    (ENNReal.ofReal (2 ^ Module.finrank ℝ E) * ∫⁻ (z : E) in Metric.closedBall 0 R, G z ∂μ) *
      μ (Metric.closedBall 0 R)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hG : Measurable G`

### `PhyslibColdAtoms.ClassicalField.ball_poincare`

**Poincaré's inequality on a ball**, with a constant that is far from the best one.

```lean
theorem PhyslibColdAtoms.ClassicalField.ball_poincare.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 < R) :
  ∃ c,
    ∫ (x : E) in Metric.closedBall 0 R, (f x - c) ^ 2 ∂μ ≤
      (2 * R) ^ 2 * 2 ^ Module.finrank ℝ E *
        ∫ (x : E) in Metric.closedBall 0 R, ‖fderiv ℝ f x‖ ^ 2 ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hf : ContDiff ℝ 1 f`
- `hR : 0 < R`

## B. A function that damping drives down

### `PhyslibColdAtoms.ClassicalField.Dynamics.drift`

The effect of damping and noise alone on the average of `W`: `∑ₖ Dₖ (Xₖ²W - (XₖU)(XₖW))`.

```lean
def PhyslibColdAtoms.ClassicalField.Dynamics.drift.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) (U W : E → ℝ) (x : E) : ℝ
```

Definition:

```lean
noncomputable def Dynamics.drift (M : Dynamics κ E) (U W : E → ℝ) (x : E) : ℝ :=
  ∑ k, M.noise k * (along (M.dir k) (along (M.dir k) W) x - along (M.dir k) U x * along (M.dir k) W x)
```

### `PhyslibColdAtoms.ClassicalField.IsLyapunov`

`W ≥ 1` falls at least at the rate `θ` outside a ball.

```lean
structure PhyslibColdAtoms.ClassicalField.IsLyapunov.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) (U W : E → ℝ) (θ b R : ℝ) : Prop
```

Definition:

```lean
structure IsLyapunov (M : Dynamics κ E) (U W : E → ℝ) (θ b R : ℝ) : Prop where
  growth : W.HasTemperateGrowth
  one_le : ∀ x, 1 ≤ W x
  rate_pos : 0 < θ
  b_nonneg : 0 ≤ b
  drift_le : ∀ x, M.drift U W x ≤ -θ * W x + (closedBall (0 : E) R).indicator (fun _ => b) x
```

### `PhyslibColdAtoms.ClassicalField.Dynamics.Elliptic`

The directions with noise see every slope, everywhere with at least the same strength `c`.

```lean
def PhyslibColdAtoms.ClassicalField.Dynamics.Elliptic.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) (c : ℝ) : Prop
```

Definition:

```lean
def Dynamics.Elliptic (M : Dynamics κ E) (c : ℝ) : Prop :=
  ∀ (x : E) (L : E →L[ℝ] ℝ), c * ‖L‖ ^ 2 ≤ ∑ k, M.noise k * L (M.dir k x) ^ 2
```

### `PhyslibColdAtoms.ClassicalField.exists_elliptic`

Finitely many constant directions that span the space are enough.

```lean
theorem PhyslibColdAtoms.ClassicalField.exists_elliptic.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} [FiniteDimensional ℝ E]
  (hD : ∀ (k : κ), 0 ≤ M.noise k) (s : Finset κ) (v : κ → E)
  (hv : ∀ k ∈ s, 0 < M.noise k ∧ ∀ (x : E), M.dir k x = v k) (hs : Submodule.span ℝ (v '' ↑s) = ⊤) :
  ∃ c > 0, M.Elliptic c
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hD : ∀ (k : κ), 0 ≤ M.noise k`
- `hv : ∀ k ∈ s, 0 < M.noise k ∧ ∀ (x : E), M.dir k x = v k`
- `hs : Submodule.span ℝ (v '' ↑s) = ⊤`

### `PhyslibColdAtoms.ClassicalField.along_div_sub`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_div_sub.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {W f : E → ℝ} (X : E → E) (hf : Differentiable ℝ f) (hW : Differentiable ℝ W)
  (hW1 : ∀ (x : E), 1 ≤ W x) (x : E) :
  PhyslibColdAtoms.ClassicalField.along X (fun x => f x ^ 2 * (W x)⁻¹) x =
    2 * f x * PhyslibColdAtoms.ClassicalField.along X f x * (W x)⁻¹ -
      f x ^ 2 * PhyslibColdAtoms.ClassicalField.along X W x * (W x)⁻¹ ^ 2
```

Hypotheses:

- `hf : Differentiable ℝ f`
- `hW : Differentiable ℝ W`
- `hW1 : ∀ (x : E), 1 ≤ W x`

### `PhyslibColdAtoms.ClassicalField.integrable_along_sq`

`∫ (Xf)² e^{-U}` exists.

```lean
theorem PhyslibColdAtoms.ClassicalField.integrable_along_sq.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  {U f : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) (hf : ContDiff ℝ 1 f)
  (hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)) (k : κ) :
  MeasureTheory.Integrable
    (fun x => PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x)) μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hf : ContDiff ℝ 1 f`
- `hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)`

### `PhyslibColdAtoms.ClassicalField.lyapunov_le`

**The step behind the gap**: `∫ f² (-ℒW/W) e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.lyapunov_le.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U W f : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hD : ∀ (k : κ), 0 ≤ M.noise k) (hW : Function.HasTemperateGrowth W) (hW1 : ∀ (x : E), 1 ≤ W x)
  (hf : ContDiff ℝ 1 f) (hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)) :
  MeasureTheory.Integrable (fun x => f x ^ 2 * (W x)⁻¹ * -M.drift U W x * Real.exp (-U x)) μ ∧
    ∫ (x : E), f x ^ 2 * (W x)⁻¹ * -M.drift U W x * Real.exp (-U x) ∂μ ≤
      ∑ k,
        M.noise k *
          ∫ (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hD : ∀ (k : κ), 0 ≤ M.noise k`
- `hW : Function.HasTemperateGrowth W`
- `hW1 : ∀ (x : E), 1 ≤ W x`
- `hf : ContDiff ℝ 1 f`
- `hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)`

### `PhyslibColdAtoms.ClassicalField.exists_gap`

**The gap.** If damping and noise drive some `W ≥ 1` down outside a ball, and the noise sees every
slope, then there is a rate `λ > 0` with `λ ∫ (f - c)² e^{-U} ≤ ∑ₖ Dₖ ∫ (Xₖf)² e^{-U}` for every `f`, with
a constant `c` that depends on `f`.

```lean
theorem PhyslibColdAtoms.ClassicalField.exists_gap.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U W : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hD : ∀ (k : κ), 0 ≤ M.noise k) {c₀ : ℝ} (hc₀ : 0 < c₀) (he : M.Elliptic c₀) {θ b R : ℝ}
  (hR : 0 < R) (hW : PhyslibColdAtoms.ClassicalField.IsLyapunov M U W θ b R) :
  ∃ lam > 0,
    ∀ (f : E → ℝ),
      ContDiff ℝ 1 f →
        PhyslibColdAtoms.ClassicalField.PolyBound f →
          PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f) →
            ∃ c,
              lam * ∫ (x : E), (f x - c) ^ 2 * Real.exp (-U x) ∂μ ≤
                ∑ k,
                  M.noise k *
                    ∫ (x : E),
                      PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hD : ∀ (k : κ), 0 ≤ M.noise k`
- `hc₀ : 0 < c₀`
- `he : M.Elliptic c₀`
- `hR : 0 < R`
- `hW : PhyslibColdAtoms.ClassicalField.IsLyapunov M U W θ b R`

### `PhyslibColdAtoms.ClassicalField.integral_sub_one_le`

The mean is the best constant.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_sub_one_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) {h : E → ℝ} (hc : Continuous h)
  (hb : PhyslibColdAtoms.ClassicalField.PolyBound h)
  (hm : ∫ (x : E), h x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U)
  (c : ℝ) :
  ∫ (x : E), (h x - 1) ^ 2 * Real.exp (-U x) ∂μ ≤ ∫ (x : E), (h x - c) ^ 2 * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hc : Continuous h`
- `hb : PhyslibColdAtoms.ClassicalField.PolyBound h`
- `hm : ∫ (x : E), h x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U`

### `PhyslibColdAtoms.ClassicalField.chiSq_decay`

**Exponential approach to the thermal state.** With a gap `λ`, every solution with total probability
one has `∫ (hₜ - 1)² e^{-U} ≤ e^{-2λ(t - s)} ∫ (hₛ - 1)² e^{-U}` for `0 < s ≤ t`.

```lean
theorem PhyslibColdAtoms.ClassicalField.chiSq_decay.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {lam : ℝ} (hlam : 0 < lam)
  (hgap :
    ∀ (f : E → ℝ),
      ContDiff ℝ 1 f →
        PhyslibColdAtoms.ClassicalField.PolyBound f →
          PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f) →
            ∃ c,
              lam * ∫ (x : E), (f x - c) ^ 2 * Real.exp (-U x) ∂μ ≤
                ∑ k,
                  M.noise k *
                    ∫ (x : E),
                      PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x) ∂μ)
  {h : ℝ → E → ℝ} (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h)
  (hm :
    ∀ (t : ℝ),
      0 < t → ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U)
  {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
  ∫ (x : E), (h t x - 1) ^ 2 * Real.exp (-U x) ∂μ ≤
    Real.exp (-(2 * lam * (t - s))) * ∫ (x : E), (h s x - 1) ^ 2 * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hlam : 0 < lam`
- `hgap : ∀ (f : E → ℝ), ContDiff ℝ 1 f → PhyslibColdAtoms.ClassicalField.PolyBound f → PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f) → ∃ c, lam * ∫ (x : E), (f x - c) ^ 2 * Real.exp (-U x) ∂μ ≤ ∑ k, M.noise k * ∫ (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x) ∂μ`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hm : ∀ (t : ℝ), 0 < t → ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U`
- `hs : 0 < s`
- `hst : s ≤ t`

### `PhyslibColdAtoms.ClassicalField.sq_integral_mul_le`

`(∫ A g e^{-U})² ≤ ∫ A² e^{-U} ∫ g² e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.sq_integral_mul_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) {A g : E → ℝ} (hA : Continuous A)
  (bA : PhyslibColdAtoms.ClassicalField.PolyBound A) (hg : Continuous g)
  (bg : PhyslibColdAtoms.ClassicalField.PolyBound g) :
  (∫ (x : E), A x * g x * Real.exp (-U x) ∂μ) ^ 2 ≤
    (∫ (x : E), A x ^ 2 * Real.exp (-U x) ∂μ) * ∫ (x : E), g x ^ 2 * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hA : Continuous A`
- `bA : PhyslibColdAtoms.ClassicalField.PolyBound A`
- `hg : Continuous g`
- `bg : PhyslibColdAtoms.ClassicalField.PolyBound g`

### `PhyslibColdAtoms.ClassicalField.average_decay`

**Every average approaches its thermal value**: with `pₜ = hₜ e^{-U}/Z`,
`|⟨A⟩ₜ - ⟨A⟩| ≤ e^{-λ(t - s)} √(⟨A²⟩ ⟨(hₛ - 1)²⟩)`, thermal averages on the right.

```lean
theorem PhyslibColdAtoms.ClassicalField.average_decay.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {lam : ℝ} (hlam : 0 < lam)
  (hgap :
    ∀ (f : E → ℝ),
      ContDiff ℝ 1 f →
        PhyslibColdAtoms.ClassicalField.PolyBound f →
          PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f) →
            ∃ c,
              lam * ∫ (x : E), (f x - c) ^ 2 * Real.exp (-U x) ∂μ ≤
                ∑ k,
                  M.noise k *
                    ∫ (x : E),
                      PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x) ∂μ)
  {h : ℝ → E → ℝ} (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h)
  (hm :
    ∀ (t : ℝ),
      0 < t → ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U)
  {A : E → ℝ} (hA : Continuous A) (bA : PhyslibColdAtoms.ClassicalField.PolyBound A) {s t : ℝ}
  (hs : 0 < s) (hst : s ≤ t) :
  |(PhyslibColdAtoms.ClassicalField.mean μ U fun x => A x * h t x) -
        PhyslibColdAtoms.ClassicalField.mean μ U A| ≤
    Real.exp (-(lam * (t - s))) *
      √((PhyslibColdAtoms.ClassicalField.mean μ U fun x => A x ^ 2) *
          PhyslibColdAtoms.ClassicalField.mean μ U fun x => (h s x - 1) ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hlam : 0 < lam`
- `hgap : ∀ (f : E → ℝ), ContDiff ℝ 1 f → PhyslibColdAtoms.ClassicalField.PolyBound f → PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f) → ∃ c, lam * ∫ (x : E), (f x - c) ^ 2 * Real.exp (-U x) ∂μ ≤ ∑ k, M.noise k * ∫ (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) f x ^ 2 * Real.exp (-U x) ∂μ`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hm : ∀ (t : ℝ), 0 < t → ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U`
- `hA : Continuous A`
- `bA : PhyslibColdAtoms.ClassicalField.PolyBound A`
- `hs : 0 < s`
- `hst : s ≤ t`
