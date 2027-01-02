# The condensate state is bounded and goes to zero far away

Module `PhyslibColdAtoms.DiluteGas.GroundBound`, source [`PhyslibColdAtoms/DiluteGas/GroundBound.lean`](../../../PhyslibColdAtoms/DiluteGas/GroundBound.lean).

## Overview

A weak solution `φ ≥ 0` of `-Δφ + wφ + 2cφ³ = νφ` is tested against the wave of a point source at `x`. The trap
and the repulsion only lower the result, and so `φ(x)` is bounded by the number of atoms within a distance 2 of `x`.

## Key results

* `weak_at_source` : the equation, tested against the wave of a point source.
* `exists_le_nearby` : **`φ(x) ≤ K (∫φ² near x)^{1/2}`** at almost every point.
* `tendsto_nearby` : the number of atoms near `x` goes to zero far away.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, section 8.6.

### `PhyslibColdAtoms.DiluteGas.sqDist_neg`

```lean
theorem PhyslibColdAtoms.DiluteGas.sqDist_neg (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.sqDist (-x) = PhyslibColdAtoms.DiluteGas.sqDist x
```

### `PhyslibColdAtoms.DiluteGas.source_sub_comm`

```lean
theorem PhyslibColdAtoms.DiluteGas.source_sub_comm (ε : ℝ) (x t : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.source ε (t - x) = PhyslibColdAtoms.DiluteGas.source ε (x - t)
```

### `PhyslibColdAtoms.DiluteGas.rest_sub_comm`

```lean
theorem PhyslibColdAtoms.DiluteGas.rest_sub_comm (x t : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.rest (t - x) = PhyslibColdAtoms.DiluteGas.rest (x - t)
```

### `PhyslibColdAtoms.DiluteGas.IsTest.shift`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.shift {η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsTest η) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.IsTest fun t => η (t - x)
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.IsWeakState`

The equation, with the derivatives on a test function.

```lean
def PhyslibColdAtoms.DiluteGas.IsWeakState (w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (c ν : ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : Prop
```

Definition:

```lean
def IsWeakState (w : Pos 3 → ℝ) (c ν : ℝ) (φ : Pos 3 → ℝ) : Prop :=
  ∀ η, IsTest η → -(∫ x, φ x * lapR η x) + (∫ x, φ x * (w x * η x)) + 2 * (c * ∫ x, φ x ^ 3 * η x) =
    ν * ∫ x, φ x * η x
```

### `PhyslibColdAtoms.DiluteGas.weak_at_source`

**The equation, tested against the wave of a point source.**

```lean
theorem PhyslibColdAtoms.DiluteGas.weak_at_source {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {c ν : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ)
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), φ t * PhyslibColdAtoms.DiluteGas.smallBall ε (t - x) =
    ((ν *
            ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3),
              φ t * PhyslibColdAtoms.DiluteGas.source ε (t - x)) -
          ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3),
            φ t * (w t * PhyslibColdAtoms.DiluteGas.source ε (t - x))) -
        2 *
          (c *
            ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3),
              φ t ^ 3 * PhyslibColdAtoms.DiluteGas.source ε (t - x)) -
      ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), φ t * PhyslibColdAtoms.DiluteGas.rest (t - x)
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hε : 0 < ε`
- `h1 : ε ≤ 1`

### `PhyslibColdAtoms.DiluteGas.nearby`

The number of atoms within a distance 2 of `x`.

```lean
def PhyslibColdAtoms.DiluteGas.nearby (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def nearby (φ : Pos 3 → ℝ) (x : Pos 3) : ℝ := ∫ t in Metric.closedBall x 2, φ t ^ 2
```

### `PhyslibColdAtoms.DiluteGas.abs_integral_le_nearby`

Cauchy and Schwarz near `x`.

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_integral_le_nearby {φ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume)
  (hη : MeasureTheory.MemLp η 2 MeasureTheory.volume) {x : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (h0 : ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), 2 < ‖t - x‖ → η t = 0) :
  |∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), φ t * η t| ≤
    √(PhyslibColdAtoms.DiluteGas.nearby φ x) * √(∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), η t ^ 2)
```

Hypotheses:

- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hη : MeasureTheory.MemLp η 2 MeasureTheory.volume`
- `h0 : ∀ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), 2 < ‖t - x‖ → η t = 0`

### `PhyslibColdAtoms.DiluteGas.two_lt_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.two_lt_sqDist {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : 2 < ‖x‖) :
  2 < PhyslibColdAtoms.DiluteGas.sqDist x
```

Hypotheses:

- `hx : 2 < ‖x‖`

### `PhyslibColdAtoms.DiluteGas.source_far`

```lean
theorem PhyslibColdAtoms.DiluteGas.source_far (ε : ℝ) {x : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hx : 2 < ‖x‖) : PhyslibColdAtoms.DiluteGas.source ε x = 0
```

Hypotheses:

- `hx : 2 < ‖x‖`

### `PhyslibColdAtoms.DiluteGas.rest_far`

```lean
theorem PhyslibColdAtoms.DiluteGas.rest_far {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hx : 2 < ‖x‖) :
  PhyslibColdAtoms.DiluteGas.rest x = 0
```

Hypotheses:

- `hx : 2 < ‖x‖`

### `PhyslibColdAtoms.DiluteGas.exists_integral_source_sq_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_integral_source_sq_le :
  ∃ C,
    ∀ ε > 0,
      ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.source ε (t - x) ^ 2 ≤
          C
```

### `PhyslibColdAtoms.DiluteGas.exists_le_nearby`

**At almost every point, the state is bounded by the number of atoms nearby.**

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_le_nearby {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν)
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ)
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume)
  (hpos : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x) :
  ∃ K,
    0 ≤ K ∧
      ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ≤ K * √(PhyslibColdAtoms.DiluteGas.nearby φ x)
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hc : 0 ≤ c`
- `hν : 0 ≤ ν`
- `h : PhyslibColdAtoms.DiluteGas.IsWeakState w c ν φ`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hpos : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x`

### `PhyslibColdAtoms.DiluteGas.nearby_small`

The number of atoms near `x` is small far away.

```lean
theorem PhyslibColdAtoms.DiluteGas.nearby_small {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ R,
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), R < ‖x‖ → PhyslibColdAtoms.DiluteGas.nearby φ x ≤ «δ»
```

Hypotheses:

- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.DiluteGas.nearby_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.nearby_le {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.nearby φ x ≤ ∫ (t : PhyslibColdAtoms.ManyAtoms.Pos 3), φ t ^ 2
```

Hypotheses:

- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
