# From a sum over the momenta of a box to an integral

Module `PhyslibColdAtoms.Condensate.BoxSum`, source [`PhyslibColdAtoms/Condensate/BoxSum.lean`](../../../PhyslibColdAtoms/Condensate/BoxSum.lean).

## Overview

In a periodic box the wave vectors are the points `h n`, `n ∈ ℤᵈ`, with `h = 2π/ℓ` for sides `ℓ`.
"Replace the sum by an integral" means `hᵈ ∑_{n ≠ 0} f(h‖n‖) → ∫ f(‖x‖) dᵈx` as `h → 0`. This file
proves it for every decreasing `f ≥ 0` whose integral over space is finite. The function may be
infinite at the origin, as the momentum distribution of a condensate is; the point `n = 0` is left
out.

The proof: the sum is the integral of the function that takes, at `x`, the value of `f` at the nearest
point of the lattice. That function is at most `f(‖x‖/C)` with a `C` that depends only on `d`, so the
limit may be taken inside the integral.

## Key results

* `measurePreserving_cell` : every integer point is the nearest one for a set of volume one.
* `summable_box`, `tendsto_box` : the sum is finite, and its limit is the integral.

### `PhyslibColdAtoms.BoxSum.len`

The Euclidean length of a list of coordinates.

```lean
def PhyslibColdAtoms.BoxSum.len.{u_1} {ι : Type u_1} [Fintype ι] (x : ι → ℝ) : ℝ
```

Definition:

```lean
noncomputable def len (x : ι → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖
```

### `PhyslibColdAtoms.BoxSum.lenInt`

The Euclidean length of an integer point.

```lean
def PhyslibColdAtoms.BoxSum.lenInt.{u_1} {ι : Type u_1} [Fintype ι] (n : ι → ℤ) : ℝ
```

Definition:

```lean
noncomputable def lenInt (n : ι → ℤ) : ℝ := len fun i => (n i : ℝ)
```

### `PhyslibColdAtoms.BoxSum.cell`

The integer point nearest to `x`.

```lean
def PhyslibColdAtoms.BoxSum.cell.{u_1} {ι : Type u_1} (x : ι → ℝ) (i : ι) : ℤ
```

Definition:

```lean
noncomputable def cell (x : ι → ℝ) (i : ι) : ℤ := round (x i)
```

### `PhyslibColdAtoms.BoxSum.len_nonneg`

```lean
theorem PhyslibColdAtoms.BoxSum.len_nonneg.{u_1} {ι : Type u_1} [Fintype ι] (x : ι → ℝ) :
  0 ≤ PhyslibColdAtoms.BoxSum.len x
```

### `PhyslibColdAtoms.BoxSum.len_smul`

```lean
theorem PhyslibColdAtoms.BoxSum.len_smul.{u_1} {ι : Type u_1} [Fintype ι] (r : ℝ) (x : ι → ℝ) :
  PhyslibColdAtoms.BoxSum.len (r • x) = |r| * PhyslibColdAtoms.BoxSum.len x
```

### `PhyslibColdAtoms.BoxSum.len_eq_zero`

```lean
theorem PhyslibColdAtoms.BoxSum.len_eq_zero.{u_1} {ι : Type u_1} [Fintype ι] {x : ι → ℝ} :
  PhyslibColdAtoms.BoxSum.len x = 0 ↔ x = 0
```

### `PhyslibColdAtoms.BoxSum.continuous_len`

```lean
theorem PhyslibColdAtoms.BoxSum.continuous_len.{u_1} {ι : Type u_1} [Fintype ι] :
  Continuous PhyslibColdAtoms.BoxSum.len
```

### `PhyslibColdAtoms.BoxSum.abs_le_len`

```lean
theorem PhyslibColdAtoms.BoxSum.abs_le_len.{u_1} {ι : Type u_1} [Fintype ι] (x : ι → ℝ) (i : ι) :
  |x i| ≤ PhyslibColdAtoms.BoxSum.len x
```

### `PhyslibColdAtoms.BoxSum.one_le_lenInt`

```lean
theorem PhyslibColdAtoms.BoxSum.one_le_lenInt.{u_1} {ι : Type u_1} [Fintype ι] {n : ι → ℤ} (hn : n ≠ 0) :
  1 ≤ PhyslibColdAtoms.BoxSum.lenInt n
```

Hypotheses:

- `hn : n ≠ 0`

### `PhyslibColdAtoms.BoxSum.lenInt_neg`

```lean
theorem PhyslibColdAtoms.BoxSum.lenInt_neg.{u_1} {ι : Type u_1} [Fintype ι] (n : ι → ℤ) :
  PhyslibColdAtoms.BoxSum.lenInt (-n) = PhyslibColdAtoms.BoxSum.lenInt n
```

### `PhyslibColdAtoms.BoxSum.lenInt_eq_zero`

```lean
theorem PhyslibColdAtoms.BoxSum.lenInt_eq_zero.{u_1} {ι : Type u_1} [Fintype ι] {n : ι → ℤ} :
  PhyslibColdAtoms.BoxSum.lenInt n = 0 ↔ n = 0
```

### `PhyslibColdAtoms.BoxSum.halfDiag`

Half the diagonal of a cell.

```lean
def PhyslibColdAtoms.BoxSum.halfDiag.{u_2} (ι : Type u_2) [Fintype ι] : ℝ
```

Definition:

```lean
noncomputable def halfDiag (ι : Type*) [Fintype ι] : ℝ := len fun _ : ι => (1 / 2 : ℝ)
```

### `PhyslibColdAtoms.BoxSum.one_add_halfDiag_pos`

```lean
theorem PhyslibColdAtoms.BoxSum.one_add_halfDiag_pos.{u_1} {ι : Type u_1} [Fintype ι] :
  0 < 1 + PhyslibColdAtoms.BoxSum.halfDiag ι
```

### `PhyslibColdAtoms.BoxSum.abs_len_sub_cell`

```lean
theorem PhyslibColdAtoms.BoxSum.abs_len_sub_cell.{u_1} {ι : Type u_1} [Fintype ι] (x : ι → ℝ) :
  |PhyslibColdAtoms.BoxSum.lenInt (PhyslibColdAtoms.BoxSum.cell x) -
        PhyslibColdAtoms.BoxSum.len x| ≤
    PhyslibColdAtoms.BoxSum.halfDiag ι
```

### `PhyslibColdAtoms.BoxSum.measurable_cell`

```lean
theorem PhyslibColdAtoms.BoxSum.measurable_cell.{u_1} {ι : Type u_1} :
  Measurable PhyslibColdAtoms.BoxSum.cell
```

### `PhyslibColdAtoms.BoxSum.measurePreserving_cell`

Every integer point is the nearest one for a cube of volume one.

```lean
theorem PhyslibColdAtoms.BoxSum.measurePreserving_cell.{u_1} {ι : Type u_1} [Fintype ι] :
  MeasureTheory.MeasurePreserving PhyslibColdAtoms.BoxSum.cell MeasureTheory.volume
    MeasureTheory.Measure.count
```

### `PhyslibColdAtoms.BoxSum.term`

The terms of the sum: `f(h‖n‖)`, without the point `n = 0`.

```lean
def PhyslibColdAtoms.BoxSum.term.{u_1} {ι : Type u_1} [Fintype ι] (f : ℝ → ℝ) (h : ℝ) (n : ι → ℤ) : ℝ
```

Definition:

```lean
noncomputable def term (f : ℝ → ℝ) (h : ℝ) (n : ι → ℤ) : ℝ :=
  open Classical in if n = 0 then 0 else f (h * lenInt n)
```

### `PhyslibColdAtoms.BoxSum.term_zero`

```lean
theorem PhyslibColdAtoms.BoxSum.term_zero.{u_1} {ι : Type u_1} [Fintype ι] (f : ℝ → ℝ) (h : ℝ) :
  PhyslibColdAtoms.BoxSum.term f h 0 = 0
```

### `PhyslibColdAtoms.BoxSum.term_of_ne`

```lean
theorem PhyslibColdAtoms.BoxSum.term_of_ne.{u_1} {ι : Type u_1} [Fintype ι] {n : ι → ℤ} (hn : n ≠ 0)
  (f : ℝ → ℝ) (h : ℝ) :
  PhyslibColdAtoms.BoxSum.term f h n = f (h * PhyslibColdAtoms.BoxSum.lenInt n)
```

Hypotheses:

- `hn : n ≠ 0`

### `PhyslibColdAtoms.BoxSum.term_nonneg`

```lean
theorem PhyslibColdAtoms.BoxSum.term_nonneg.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ}
  (h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r) {h : ℝ} (hh : 0 < h) (n : ι → ℤ) :
  0 ≤ PhyslibColdAtoms.BoxSum.term f h n
```

Hypotheses:

- `h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r`
- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.term_cell_le`

`f` at the nearest point of the lattice is at most `f(‖x‖/C)`, `C = 1 + ` half the diagonal.

```lean
theorem PhyslibColdAtoms.BoxSum.term_cell_le.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ}
  (h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Set.Ioi 0)) {h : ℝ} (hh : 0 < h) {x : ι → ℝ}
  (hx : x ≠ 0) :
  PhyslibColdAtoms.BoxSum.term f h (PhyslibColdAtoms.BoxSum.cell (h⁻¹ • x)) ≤
    f (PhyslibColdAtoms.BoxSum.len ((1 + PhyslibColdAtoms.BoxSum.halfDiag ι)⁻¹ • x))
```

Hypotheses:

- `h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r`
- `hf : AntitoneOn f (Set.Ioi 0)`
- `hh : 0 < h`
- `hx : x ≠ 0`

### `PhyslibColdAtoms.BoxSum.integrable_len`

```lean
theorem PhyslibColdAtoms.BoxSum.integrable_len.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ}
  (hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume) :
  MeasureTheory.Integrable (fun x => f (PhyslibColdAtoms.BoxSum.len x)) MeasureTheory.volume
```

Hypotheses:

- `hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume`

### `PhyslibColdAtoms.BoxSum.measurable_term`

```lean
theorem PhyslibColdAtoms.BoxSum.measurable_term.{u_1} {ι : Type u_1} [Fintype ι] (f : ℝ → ℝ) (h : ℝ) :
  Measurable (PhyslibColdAtoms.BoxSum.term f h)
```

### `PhyslibColdAtoms.BoxSum.measurable_step`

```lean
theorem PhyslibColdAtoms.BoxSum.measurable_step.{u_1} {ι : Type u_1} [Fintype ι] (f : ℝ → ℝ) (h : ℝ) :
  Measurable fun x => PhyslibColdAtoms.BoxSum.term f h (PhyslibColdAtoms.BoxSum.cell (h⁻¹ • x))
```

### `PhyslibColdAtoms.BoxSum.ae_ne_zero`

```lean
theorem PhyslibColdAtoms.BoxSum.ae_ne_zero.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] :
  ∀ᵐ (x : ι → ℝ), x ≠ 0
```

Hypotheses:

- `[Nonempty ι]`

### `PhyslibColdAtoms.BoxSum.integrable_term`

```lean
theorem PhyslibColdAtoms.BoxSum.integrable_term.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ} [Nonempty ι]
  (h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Set.Ioi 0))
  (hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume) {h : ℝ} (hh : 0 < h) :
  MeasureTheory.Integrable
    (fun x => PhyslibColdAtoms.BoxSum.term f h (PhyslibColdAtoms.BoxSum.cell (h⁻¹ • x)))
    MeasureTheory.volume
```

Hypotheses:

- `[Nonempty ι]`
- `h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r`
- `hf : AntitoneOn f (Set.Ioi 0)`
- `hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume`
- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.summable_box`

The sum over the lattice is finite.

```lean
theorem PhyslibColdAtoms.BoxSum.summable_box.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ} [Nonempty ι]
  (h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Set.Ioi 0))
  (hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume) {h : ℝ} (hh : 0 < h) :
  Summable (PhyslibColdAtoms.BoxSum.term f h)
```

Hypotheses:

- `[Nonempty ι]`
- `h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r`
- `hf : AntitoneOn f (Set.Ioi 0)`
- `hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume`
- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.box_eq_integral`

The sum is the integral of a step function.

```lean
theorem PhyslibColdAtoms.BoxSum.box_eq_integral.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ} [Nonempty ι]
  (h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Set.Ioi 0))
  (hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume) {h : ℝ} (hh : 0 < h) :
  h ^ Fintype.card ι * ∑' (n : ι → ℤ), PhyslibColdAtoms.BoxSum.term f h n =
    ∫ (x : ι → ℝ), PhyslibColdAtoms.BoxSum.term f h (PhyslibColdAtoms.BoxSum.cell (h⁻¹ • x))
```

Hypotheses:

- `[Nonempty ι]`
- `h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r`
- `hf : AntitoneOn f (Set.Ioi 0)`
- `hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume`
- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.tendsto_box`

**From the sum over a box to an integral.** For a decreasing `f ≥ 0` that is continuous on
`(0, ∞)` and has a finite integral over space, `hᵈ ∑_{n ≠ 0} f(h‖n‖) → ∫ f(‖x‖) dᵈx` as `h → 0`.

```lean
theorem PhyslibColdAtoms.BoxSum.tendsto_box.{u_1} {ι : Type u_1} [Fintype ι] {f : ℝ → ℝ} [Nonempty ι]
  (h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r) (hf : AntitoneOn f (Set.Ioi 0))
  (hc : ContinuousOn f (Set.Ioi 0))
  (hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume) :
  Filter.Tendsto (fun h => h ^ Fintype.card ι * ∑' (n : ι → ℤ), PhyslibColdAtoms.BoxSum.term f h n)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ (x : EuclideanSpace ℝ ι), f ‖x‖))
```

Hypotheses:

- `[Nonempty ι]`
- `h0 : ∀ (r : ℝ), 0 < r → 0 ≤ f r`
- `hf : AntitoneOn f (Set.Ioi 0)`
- `hc : ContinuousOn f (Set.Ioi 0)`
- `hint : MeasureTheory.Integrable (fun x => f ‖x‖) MeasureTheory.volume`
