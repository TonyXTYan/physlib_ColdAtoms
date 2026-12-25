# The field of many point sources is smooth

Module `PhyslibColdAtoms.DiluteGas.SourceField`, source [`PhyslibColdAtoms/DiluteGas/SourceField.lean`](../../../PhyslibColdAtoms/DiluteGas/SourceField.lean).

## Overview

Sources of density `g` make the field `F(x) = ∫g(t) S(x - t)dt`, with `S` the wave of one point source. The field
has one derivative more than its sources have: it is `C¹` when `g` is bounded, and `C²` when `g` is `C¹`.

## Key results

* `contDiff_field_one` : bounded sources make a `C¹` field.
* `contDiff_field_two` : `C¹` sources make a `C²` field.
* `tendsto_smallBall` : the average over a small ball goes to the value, at almost every point.

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed. (2001), theorem 10.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, section 4.1.

## A. Two limits of integrals

### `PhyslibColdAtoms.DiluteGas.tiny`

The radius `1/(n+1)` of the small ball.

```lean
def PhyslibColdAtoms.DiluteGas.tiny (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def tiny (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
```

### `PhyslibColdAtoms.DiluteGas.tiny_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.tiny_pos (n : ℕ) : 0 < PhyslibColdAtoms.DiluteGas.tiny n
```

### `PhyslibColdAtoms.DiluteGas.tiny_le_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.tiny_le_one (n : ℕ) : PhyslibColdAtoms.DiluteGas.tiny n ≤ 1
```

### `PhyslibColdAtoms.DiluteGas.tendsto_tiny`

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_tiny :
  Filter.Tendsto PhyslibColdAtoms.DiluteGas.tiny Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.DiluteGas.eventually_source_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.eventually_source_eq {x : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hx : x ≠ 0) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    PhyslibColdAtoms.DiluteGas.source (PhyslibColdAtoms.DiluteGas.tiny n) x =
        PhyslibColdAtoms.DiluteGas.source₀ x ∧
      ∀ (a : Fin 3),
        2 * x a *
            PhyslibColdAtoms.DiluteGas.sourceSlope (PhyslibColdAtoms.DiluteGas.tiny n)
              (PhyslibColdAtoms.DiluteGas.sqDist x) =
          PhyslibColdAtoms.DiluteGas.slope₀ a x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.DiluteGas.ae_ne_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.ae_ne_zero : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x ≠ 0
```

### `PhyslibColdAtoms.DiluteGas.tendsto_integral_abs_sub`

If functions with one integrable bound become equal to `f` at every point but the source, then the integral
of the difference goes to zero.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_integral_abs_sub {f : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {f₀ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {C : ℝ} (hf : ∀ (n : ℕ), Continuous (f n))
  (hC :
    ∀ (n : ℕ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x ≠ 0 → |f n x| ≤ C * PhyslibColdAtoms.DiluteGas.invSq x)
  (h : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x ≠ 0 → ∀ᶠ (n : ℕ) in Filter.atTop, f n x = f₀ x) :
  MeasureTheory.Integrable f₀ MeasureTheory.volume ∧
    Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |f n x - f₀ x|) Filter.atTop
      (nhds 0)
```

Hypotheses:

- `hf : ∀ (n : ℕ), Continuous (f n)`
- `hC : ∀ (n : ℕ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x ≠ 0 → |f n x| ≤ C * PhyslibColdAtoms.DiluteGas.invSq x`
- `h : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x ≠ 0 → ∀ᶠ (n : ℕ) in Filter.atTop, f n x = f₀ x`

### `PhyslibColdAtoms.DiluteGas.fderiv_source_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_source_zero {ε : ℝ} (hε : 0 < ε)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  (fderiv ℝ (PhyslibColdAtoms.DiluteGas.source ε) x) (Pi.single a 1) =
    2 * x a * PhyslibColdAtoms.DiluteGas.sourceSlope ε (PhyslibColdAtoms.DiluteGas.sqDist x)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.source_limit`

```lean
theorem PhyslibColdAtoms.DiluteGas.source_limit :
  MeasureTheory.Integrable PhyslibColdAtoms.DiluteGas.source₀ MeasureTheory.volume ∧
    Filter.Tendsto
      (fun n =>
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
          |PhyslibColdAtoms.DiluteGas.source (PhyslibColdAtoms.DiluteGas.tiny n) x -
              PhyslibColdAtoms.DiluteGas.source₀ x|)
      Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.DiluteGas.slope_limit`

```lean
theorem PhyslibColdAtoms.DiluteGas.slope_limit (a : Fin 3) :
  MeasureTheory.Integrable (PhyslibColdAtoms.DiluteGas.slope₀ a) MeasureTheory.volume ∧
    Filter.Tendsto
      (fun n =>
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
          |(fderiv ℝ (PhyslibColdAtoms.DiluteGas.source (PhyslibColdAtoms.DiluteGas.tiny n)) x)
                (Pi.single a 1) -
              PhyslibColdAtoms.DiluteGas.slope₀ a x|)
      Filter.atTop (nhds 0)
```

## B. Bounded sources

### `PhyslibColdAtoms.DiluteGas.field`

The field of sources with density `g`.

```lean
def PhyslibColdAtoms.DiluteGas.field (g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def field (g : Pos 3 → ℝ) (x : Pos 3) : ℝ := ∫ t, g t * source₀ (x - t)
```

### `PhyslibColdAtoms.DiluteGas.field_sub_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.field_sub_le {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume) {A : ℝ}
  (hA : ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), |g t| ≤ A)
  {k k₀ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hk : MeasureTheory.Integrable k MeasureTheory.volume)
  (hk₀ : MeasureTheory.Integrable k₀ MeasureTheory.volume) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  |(∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), g t * k (x - t)) -
        ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), g t * k₀ (x - t)| ≤
    A * ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos 3), |k z - k₀ z|
```

Hypotheses:

- `hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume`
- `hA : ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), |g t| ≤ A`
- `hk : MeasureTheory.Integrable k MeasureTheory.volume`
- `hk₀ : MeasureTheory.Integrable k₀ MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.norm_le_sum_axes`

The norm of a linear form from its values on the axes.

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_le_sum_axes (D : PhyslibColdAtoms.ManyAtoms.Pos 3 →L[ℝ] ℝ) :
  ‖D‖ ≤ ∑ a, |D (Pi.single a 1)|
```

### `PhyslibColdAtoms.DiluteGas.contDiff_field_one`

**Bounded sources make a `C¹` field.**

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_field_one {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) {A : ℝ}
  (hA : ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), |g t| ≤ A) :
  ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.field g)
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`
- `hA : ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), |g t| ≤ A`

### `PhyslibColdAtoms.DiluteGas.contDiff_field_two`

**Smooth sources make a field with two derivatives.**

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_field_two {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
  ContDiff ℝ 2 (PhyslibColdAtoms.DiluteGas.field g)
```

Hypotheses:

- `hg : ContDiff ℝ 1 g`
- `hc : HasCompactSupport g`

## C. Sources that are only bounded nearby

### `PhyslibColdAtoms.DiluteGas.source₀_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.source₀_eq_zero {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : 2 < ‖x‖) :
  PhyslibColdAtoms.DiluteGas.source₀ x = 0
```

Hypotheses:

- `hx : 2 < ‖x‖`

### `PhyslibColdAtoms.DiluteGas.field_eq_cutoff`

Near a point, the field needs the nearby sources only.

```lean
theorem PhyslibColdAtoms.DiluteGas.field_eq_cutoff (g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (x₀ : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.field g =ᶠ[nhds x₀]
    PhyslibColdAtoms.DiluteGas.field fun t => PhyslibColdAtoms.DiluteGas.cutoff (‖x₀‖ + 3) t * g t
```

### `PhyslibColdAtoms.DiluteGas.cutoff_sources`

Cut off, sources that are bounded on every bounded set are bounded and integrable.

```lean
theorem PhyslibColdAtoms.DiluteGas.cutoff_sources {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
  (hb : ∀ (R : ℝ), ∃ A, ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖t‖ ≤ R → |g t| ≤ A) {R : ℝ}
  (hR0 : 0 < R) :
  ∃ A,
    (∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), |PhyslibColdAtoms.DiluteGas.cutoff R t * g t| ≤ A) ∧
      MeasureTheory.Integrable (fun t => PhyslibColdAtoms.DiluteGas.cutoff R t * g t)
        MeasureTheory.volume
```

Hypotheses:

- `hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume`
- `hb : ∀ (R : ℝ), ∃ A, ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖t‖ ≤ R → |g t| ≤ A`
- `hR0 : 0 < R`

### `PhyslibColdAtoms.DiluteGas.contDiff_field_one_of_local`

Sources that are bounded on every bounded set make a `C¹` field.

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_field_one_of_local {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
  (hb : ∀ (R : ℝ), ∃ A, ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖t‖ ≤ R → |g t| ≤ A) :
  ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.field g)
```

Hypotheses:

- `hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume`
- `hb : ∀ (R : ℝ), ∃ A, ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖t‖ ≤ R → |g t| ≤ A`

### `PhyslibColdAtoms.DiluteGas.tendsto_field_of_local`

The field of the rounded sources goes to the field of the sources.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_field_of_local {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
  (hb : ∀ (R : ℝ), ∃ A, ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖t‖ ≤ R → |g t| ≤ A)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  Filter.Tendsto
    (fun n =>
      ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3),
        g t * PhyslibColdAtoms.DiluteGas.source (PhyslibColdAtoms.DiluteGas.tiny n) (x - t))
    Filter.atTop (nhds (PhyslibColdAtoms.DiluteGas.field g x))
```

Hypotheses:

- `hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume`
- `hb : ∀ (R : ℝ), ∃ A, ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖t‖ ≤ R → |g t| ≤ A`

### `PhyslibColdAtoms.DiluteGas.contDiff_field_two_of_local`

`C¹` sources make a `C²` field.

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_field_two_of_local {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : ContDiff ℝ 1 g) : ContDiff ℝ 2 (PhyslibColdAtoms.DiluteGas.field g)
```

Hypotheses:

- `hg : ContDiff ℝ 1 g`

### `PhyslibColdAtoms.DiluteGas.contDiff_smooth_average`

A field that is smoothed by a test function is smooth.

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_smooth_average {f η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : MeasureTheory.LocallyIntegrable f MeasureTheory.volume)
  (hη : PhyslibColdAtoms.DiluteGas.IsTest η) :
  ContDiff ℝ 2 fun x => ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), f t * η (x - t)
```

Hypotheses:

- `hf : MeasureTheory.LocallyIntegrable f MeasureTheory.volume`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

## D. The average over a small ball

### `PhyslibColdAtoms.DiluteGas.volume_closedBall_real`

```lean
theorem PhyslibColdAtoms.DiluteGas.volume_closedBall_real (x : PhyslibColdAtoms.ManyAtoms.Pos 3) {r : ℝ}
  (hr : 0 ≤ r) : MeasureTheory.volume.real (Metric.closedBall x r) = (2 * r) ^ 3
```

Hypotheses:

- `hr : 0 ≤ r`

### `PhyslibColdAtoms.DiluteGas.tendsto_smallBall`

**The average over a small ball goes to the value**, at almost every point.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_smallBall {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : MeasureTheory.LocallyIntegrable f MeasureTheory.volume) :
  ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
    Filter.Tendsto
      (fun n =>
        ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3),
          f t * PhyslibColdAtoms.DiluteGas.smallBall (PhyslibColdAtoms.DiluteGas.tiny n) (t - x))
      Filter.atTop (nhds (f x))
```

Hypotheses:

- `hf : MeasureTheory.LocallyIntegrable f MeasureTheory.volume`
