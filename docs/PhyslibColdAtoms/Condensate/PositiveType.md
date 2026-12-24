# Interactions of positive type

Module `PhyslibColdAtoms.Condensate.PositiveType`, source [`PhyslibColdAtoms/Condensate/PositiveType.lean`](../../../PhyslibColdAtoms/Condensate/PositiveType.lean).

## Overview

A pair interaction `w` is of *positive type* if `∑ᵢⱼ cᵢcⱼ w(xᵢ - xⱼ) ≥ 0` for any points `xᵢ` and real
numbers `cᵢ`. This says that no arrangement of positive and negative charges, interacting through `w`
with self-energies included, has a negative energy. A `w` whose Fourier transform is not negative is
of this kind.

For such a `w` the energy of `n` atoms can be compared with that of a smooth cloud: put the `n` atoms
as positive charges into a negative cloud `P`. That the total is not negative is a lower bound for
the energy of the atoms by an energy *linear* in where they are (`nonneg_against`). This is what the
mean-field limit needs.

## Key results

* `IsPositiveType.abs_le` : `|w(x)| ≤ w(0)`.
* `IsPositiveType.nonneg_against` : `0 ≤ ∑ᵢⱼ w(xᵢ - xⱼ) - 2c ∑ᵢ ∫ w(xᵢ - y) dP(y) + c² ∬ w dP dP`, for any
  probability distribution `P`. The cloud is reached by drawing `K → ∞` independent points from `P`,
  so nothing is asked of `w` but that it is measurable.
* `isPositiveType_cosTransform` : `w(x) = ∫ g(k) cos(k·x) dk` with `g ≥ 0` is of positive type.
* `cosTransform_eq_sub` : with `g` of any sign, `w` is a difference of two interactions of positive
  type.
* `isPositiveType_gaussian` : `e^{-a|x|²}` is of positive type.

## A. Averages over independent samples

### `PhyslibColdAtoms.ManyAtoms.map_sample_pair`

Two different samples are distributed as `P ⊗ P`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.map_sample_pair.{u_1} {E : Type u_1} [MeasurableSpace E]
  {P : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure P] {K : ℕ} {k l : Fin K}
  (h : k ≠ l) :
  MeasureTheory.Measure.map (fun Y => (Y k, Y l)) (MeasureTheory.Measure.pi fun x => P) = P.prod P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : k ≠ l`

### `PhyslibColdAtoms.ManyAtoms.integral_sample_pair`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_sample_pair.{u_1} {E : Type u_1} [MeasurableSpace E]
  {P : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure P] {K : ℕ} {F : E × E → ℝ}
  (hF : Measurable F) {k l : Fin K} (h : k ≠ l) :
  (∫ (Y : Fin K → E), F (Y k, Y l) ∂MeasureTheory.Measure.pi fun x => P) =
    ∫ (z : E × E), F z ∂P.prod P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hF : Measurable F`
- `h : k ≠ l`

### `PhyslibColdAtoms.ManyAtoms.integrable_of_bdd`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_of_bdd.{u_2} {α : Type u_2} [MeasurableSpace α]
  {ν : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f)
  {C : ℝ} (hC : ∀ (x : α), |f x| ≤ C) : MeasureTheory.Integrable f ν
```

Hypotheses:

- `[MeasureTheory.IsFiniteMeasure ν]`
- `hf : Measurable f`
- `hC : ∀ (x : α), |f x| ≤ C`

### `PhyslibColdAtoms.ManyAtoms.integral_sample_sum`

The average of a double sum over `K` samples. The diagonal is counted apart.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_sample_sum.{u_1} {E : Type u_1} [MeasurableSpace E]
  {P : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure P] {K : ℕ} {F : E × E → ℝ}
  (hF : Measurable F) {C : ℝ} (hC : ∀ (z : E × E), |F z| ≤ C) :
  (∫ (Y : Fin K → E), ∑ k, ∑ l, F (Y k, Y l) ∂MeasureTheory.Measure.pi fun x => P) =
    ↑K * (↑K - 1) * ∫ (z : E × E), F z ∂P.prod P + ↑K * ∫ (y : E), F (y, y) ∂P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hF : Measurable F`
- `hC : ∀ (z : E × E), |F z| ≤ C`

### `PhyslibColdAtoms.ManyAtoms.nonneg_of_forall_sample`

What holds up to `b / K` for every number `K` of samples holds exactly.

```lean
theorem PhyslibColdAtoms.ManyAtoms.nonneg_of_forall_sample {a b : ℝ}
  (h : ∀ (K : ℕ), 0 < K → 0 ≤ a + b / ↑K) : 0 ≤ a
```

Hypotheses:

- `h : ∀ (K : ℕ), 0 < K → 0 ≤ a + b / ↑K`

## B. Positive type

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType`

An even interaction for which no arrangement of charges has a negative energy.

```lean
structure PhyslibColdAtoms.ManyAtoms.IsPositiveType {d : ℕ} (w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) : Prop
```

Definition:

```lean
structure IsPositiveType (w : Pos d → ℝ) : Prop where
  even : ∀ x, w (-x) = w x
  sum_nonneg : ∀ (n : ℕ) (x : Fin n → Pos d) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * w (x i - x j)
```

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.sum_nonneg'`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.sum_nonneg'.{u_1} {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  {ι : Type u_1} [Fintype ι] (x : ι → PhyslibColdAtoms.ManyAtoms.Pos d) (c : ι → ℝ) :
  0 ≤ ∑ i, ∑ j, c i * c j * w (x i - x j)
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.abs_le`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.abs_le {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  |w x| ≤ w 0
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.zero_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.zero_nonneg {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) :
  0 ≤ w 0
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.symm`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.symm {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (x y : PhyslibColdAtoms.ManyAtoms.Pos d) :
  w (x - y) = w (y - x)
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.zero`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.zero {d : ℕ} :
  PhyslibColdAtoms.ManyAtoms.IsPositiveType fun x => 0
```

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.add`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.add {d : ℕ} {w w' : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  (hw' : PhyslibColdAtoms.ManyAtoms.IsPositiveType w') :
  PhyslibColdAtoms.ManyAtoms.IsPositiveType fun x => w x + w' x
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hw' : PhyslibColdAtoms.ManyAtoms.IsPositiveType w'`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.const_mul {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  {a : ℝ} (ha : 0 ≤ a) : PhyslibColdAtoms.ManyAtoms.IsPositiveType fun x => a * w x
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `ha : 0 ≤ a`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.nonneg_against`

**Atoms in a cloud of opposite charge.** For any probability distribution `P` and any charge `c`
of the cloud, the energy of `n` atoms is at least `2c ∑ᵢ ∫ w(xᵢ - y) dP(y) - c² ∬ w dP dP`, with the
self-energy `w(0)` of each atom included.

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.nonneg_against {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  (hm : Measurable w) (P : MeasureTheory.Measure (PhyslibColdAtoms.ManyAtoms.Pos d))
  [MeasureTheory.IsProbabilityMeasure P] {n : ℕ} (x : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d)
  (c : ℝ) :
  0 ≤
    ∑ i, ∑ j, w (x i - x j) -
        2 * c * ∑ i, ∫ (y : PhyslibColdAtoms.ManyAtoms.Pos d), w (x i - y) ∂P +
      c ^ 2 *
        ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
          w (z.1 - z.2) ∂P.prod P
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hm : Measurable w`
- `[MeasureTheory.IsProbabilityMeasure P]`

### `PhyslibColdAtoms.ManyAtoms.IsPositiveType.integral_nonneg_self`

The energy of a cloud is not negative.

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsPositiveType.integral_nonneg_self {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  (hm : Measurable w) (P : MeasureTheory.Measure (PhyslibColdAtoms.ManyAtoms.Pos d))
  [MeasureTheory.IsProbabilityMeasure P] :
  0 ≤
    ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
      w (z.1 - z.2) ∂P.prod P
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hm : Measurable w`
- `[MeasureTheory.IsProbabilityMeasure P]`

## C. Examples

### `PhyslibColdAtoms.ManyAtoms.isPositiveType_cos`

```lean
theorem PhyslibColdAtoms.ManyAtoms.isPositiveType_cos {d : ℕ} (k : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.IsPositiveType fun x => Real.cos (∑ a, k a * x a)
```

### `PhyslibColdAtoms.ManyAtoms.cosTransform`

The interaction `w(x) = ∫ g(k) cos(k·x) dk` with the Fourier transform `g`.

```lean
def PhyslibColdAtoms.ManyAtoms.cosTransform {d : ℕ} (g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def cosTransform (g : Pos d → ℝ) (x : Pos d) : ℝ :=
  ∫ k, g k * Real.cos (∑ a, k a * x a)
```

### `PhyslibColdAtoms.ManyAtoms.integrable_cosTransform`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_cosTransform {d : ℕ}
  {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hg : MeasureTheory.Integrable g MeasureTheory.volume)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  MeasureTheory.Integrable (fun k => g k * Real.cos (∑ a, k a * x a)) MeasureTheory.volume
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.measurable_cosTransform`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurable_cosTransform {d : ℕ}
  {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) :
  Measurable (PhyslibColdAtoms.ManyAtoms.cosTransform g)
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.isPositiveType_cosTransform`

**A Fourier transform that is not negative gives an interaction of positive type.**

```lean
theorem PhyslibColdAtoms.ManyAtoms.isPositiveType_cosTransform {d : ℕ}
  {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hg : MeasureTheory.Integrable g MeasureTheory.volume)
  (h0 : ∀ (k : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ g k) :
  PhyslibColdAtoms.ManyAtoms.IsPositiveType (PhyslibColdAtoms.ManyAtoms.cosTransform g)
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`
- `h0 : ∀ (k : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ g k`

### `PhyslibColdAtoms.ManyAtoms.cosTransform_eq_sub`

An interaction with any integrable Fourier transform is a difference of two of positive type.

```lean
theorem PhyslibColdAtoms.ManyAtoms.cosTransform_eq_sub {d : ℕ} {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.cosTransform g x =
    PhyslibColdAtoms.ManyAtoms.cosTransform (fun k => max (g k) 0) x -
      PhyslibColdAtoms.ManyAtoms.cosTransform (fun k => max (-g k) 0) x
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.cosTransform_gaussian`

The Fourier transform of a Gaussian, as an integral over `cos(k·x)`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.cosTransform_gaussian {d : ℕ} {b : ℝ} (hb : 0 < b)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.cosTransform (fun k => Real.exp (-b * ∑ a, k a ^ 2)) x =
    (Real.pi / b) ^ (↑d / 2) * Real.exp ((-∑ a, x a ^ 2) / (4 * b))
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.ManyAtoms.isPositiveType_gaussian`

**A Gaussian repulsion is of positive type.**

```lean
theorem PhyslibColdAtoms.ManyAtoms.isPositiveType_gaussian {d : ℕ} {a : ℝ} (ha : 0 < a) :
  PhyslibColdAtoms.ManyAtoms.IsPositiveType fun x => Real.exp (-a * ∑ i, x i ^ 2)
```

Hypotheses:

- `ha : 0 < a`
