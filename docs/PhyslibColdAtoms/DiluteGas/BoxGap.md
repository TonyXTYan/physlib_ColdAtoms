# The kinetic energy of atoms in a box keeps their wave nearly constant

Module `PhyslibColdAtoms.DiluteGas.BoxGap`, source [`PhyslibColdAtoms/DiluteGas/BoxGap.lean`](../../../PhyslibColdAtoms/DiluteGas/BoxGap.lean).

## Overview

`N` atoms in a cube of side `ℓ`, with no condition on the wave at the walls. The state of lowest kinetic
energy is constant. Any other wave `Ψ` pays for its deviation from the constant:

  `⟨|Ψ|²⟩ - |⟨Ψ⟩|² ≤ (ℓ²/2) ∑ᵢ ⟨|∇ᵢΨ|²⟩`,

where `⟨·⟩` is the average over all positions in the cube. The factor does not depend on the number of
atoms. (The best factor is `ℓ²/π²`.)

## Key results

* `integral_norm_sq_eq` : the variance is half the mean squared difference of two independent samples.
* `integral_norm_sq_le_sum` : the variance of a function of independent variables is at most the sum of
  the variances in each variable (Efron and Stein).
* `box_gap` : the bound above.

## A. Independent variables

### `PhyslibColdAtoms.DiluteGas.integrable_of_bdd`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_of_bdd.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {F : Type u_2}
  [NormedAddCommGroup F] {f : E → F} (hf : MeasureTheory.AEStronglyMeasurable f μ) {C : ℝ}
  (hC : ∀ (x : E), ‖f x‖ ≤ C) : MeasureTheory.Integrable f μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : MeasureTheory.AEStronglyMeasurable f μ`
- `hC : ∀ (x : E), ‖f x‖ ≤ C`

### `PhyslibColdAtoms.DiluteGas.integral_norm_sq_eq`

**The variance from two independent samples**: `⟨|f|²⟩ = |⟨f⟩|² + ½⟨|f(x) - f(y)|²⟩`.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_norm_sq_eq.{u_1} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {f : E → ℂ}
  (hf : Measurable f) {C : ℝ} (hC : ∀ (x : E), ‖f x‖ ≤ C) :
  ∫ (x : E), ‖f x‖ ^ 2 ∂μ =
    ‖∫ (x : E), f x ∂μ‖ ^ 2 + 1 / 2 * ∫ (x : E), ∫ (y : E), ‖f x - f y‖ ^ 2 ∂μ ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : Measurable f`
- `hC : ∀ (x : E), ‖f x‖ ≤ C`

### `PhyslibColdAtoms.DiluteGas.norm_integral_sq_le`

`|⟨f⟩|² ≤ ⟨|f|²⟩`.

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_integral_sq_le.{u_1} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {f : E → ℂ}
  (hf : Measurable f) {C : ℝ} (hC : ∀ (x : E), ‖f x‖ ≤ C) :
  ‖∫ (x : E), f x ∂μ‖ ^ 2 ≤ ∫ (x : E), ‖f x‖ ^ 2 ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : Measurable f`
- `hC : ∀ (x : E), ‖f x‖ ≤ C`

### `PhyslibColdAtoms.DiluteGas.variation`

How much `f` varies with its variable number `i`: `½⟨|f(X) - f(X with xᵢ redrawn)|²⟩`.

```lean
def PhyslibColdAtoms.DiluteGas.variation.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  (μ : MeasureTheory.Measure E) {ι : Type u_2} [Fintype ι] [DecidableEq ι] (i : ι)
  (f : (ι → E) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def variation (μ : Measure E) {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : (ι → E) → ℂ) : ℝ :=
  1 / 2 * ∫ X, ∫ y, ‖f X - f (update X i y)‖ ^ 2 ∂μ ∂(Measure.pi fun _ : ι => μ)
```

### `PhyslibColdAtoms.DiluteGas.measurable_cons`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_cons.{u_1} {E : Type u_1} [MeasurableSpace E] {n : ℕ} :
  Measurable fun z => Fin.cons z.1 z.2
```

### `PhyslibColdAtoms.DiluteGas.integral_pi_succ`

An average over `n + 1` variables, first over the later ones.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_pi_succ.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {F : Type u_2}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {h : (Fin (n + 1) → E) → F}
  (hm : MeasureTheory.StronglyMeasurable h) {C : ℝ} (hC : ∀ (X : Fin (n + 1) → E), ‖h X‖ ≤ C) :
  (∫ (X : Fin (n + 1) → E), h X ∂MeasureTheory.Measure.pi fun x => μ) =
    ∫ (Y : Fin n → E), ∫ (x : E), h (Fin.cons x Y) ∂μ ∂MeasureTheory.Measure.pi fun x => μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hm : MeasureTheory.StronglyMeasurable h`
- `hC : ∀ (X : Fin (n + 1) → E), ‖h X‖ ≤ C`

### `PhyslibColdAtoms.DiluteGas.integral_norm_sq_le_sum`

**Independent variables**: the variance of `f(x₁, …, xₙ)` is at most the sum of the parts that come
from one variable each.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_norm_sq_le_sum.{u_1} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} {f : (Fin n → E) → ℂ}
  (hf : Measurable f) {C : ℝ} (hC : ∀ (X : Fin n → E), ‖f X‖ ≤ C) :
  (∫ (X : Fin n → E), ‖f X‖ ^ 2 ∂MeasureTheory.Measure.pi fun x => μ) ≤
    ‖∫ (X : Fin n → E), f X ∂MeasureTheory.Measure.pi fun x => μ‖ ^ 2 +
      ∑ i, PhyslibColdAtoms.DiluteGas.variation μ i f
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : Measurable f`
- `hC : ∀ (X : Fin n → E), ‖f X‖ ≤ C`

### `PhyslibColdAtoms.DiluteGas.measurable_update_pair`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_update_pair.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {ι : Type u_2} [DecidableEq ι] (i : ι) : Measurable fun z => Function.update z.1 i z.2
```

### `PhyslibColdAtoms.DiluteGas.integral_norm_sq_le_sum'`

The same for variables with any labels.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_norm_sq_le_sum'.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {f : (ι → E) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ (X : ι → E), ‖f X‖ ≤ C) :
  (∫ (X : ι → E), ‖f X‖ ^ 2 ∂MeasureTheory.Measure.pi fun x => μ) ≤
    ‖∫ (X : ι → E), f X ∂MeasureTheory.Measure.pi fun x => μ‖ ^ 2 +
      ∑ i, PhyslibColdAtoms.DiluteGas.variation μ i f
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : Measurable f`
- `hC : ∀ (X : ι → E), ‖f X‖ ≤ C`

### `PhyslibColdAtoms.DiluteGas.measurePreserving_redraw`

Redrawing one of many independent variables changes no average.

```lean
theorem PhyslibColdAtoms.DiluteGas.measurePreserving_redraw.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] (i : ι) :
  MeasureTheory.MeasurePreserving (fun z => Function.update z.1 i z.2)
    ((MeasureTheory.Measure.pi fun x => μ).prod μ) (MeasureTheory.Measure.pi fun x => μ)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`

### `PhyslibColdAtoms.DiluteGas.integral_redraw`

An average over all variables, with variable number `i` averaged first.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_redraw.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] (i : ι) {H : (ι → E) → ℝ}
  (hH : MeasureTheory.Integrable H (MeasureTheory.Measure.pi fun x => μ)) :
  MeasureTheory.Integrable (fun X => ∫ (x : E), H (Function.update X i x) ∂μ)
      (MeasureTheory.Measure.pi fun x => μ) ∧
    (∫ (X : ι → E), ∫ (x : E), H (Function.update X i x) ∂μ ∂MeasureTheory.Measure.pi fun x => μ) =
      ∫ (X : ι → E), H X ∂MeasureTheory.Measure.pi fun x => μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hH : MeasureTheory.Integrable H (MeasureTheory.Measure.pi fun x => μ)`

### `PhyslibColdAtoms.DiluteGas.variance_le_sum`

**The variance from bounds in each variable.**

```lean
theorem PhyslibColdAtoms.DiluteGas.variance_le_sum.{u_1, u_2} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {f : (ι → E) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ (X : ι → E), ‖f X‖ ≤ C)
  {G : ι → (ι → E) → ℝ}
  (hG : ∀ (i : ι), MeasureTheory.Integrable (G i) (MeasureTheory.Measure.pi fun x => μ))
  (h :
    ∀ (i : ι),
      ∀ᵐ (X : ι → E) ∂MeasureTheory.Measure.pi fun x => μ,
        1 / 2 *
            ∫ (x : E),
              ∫ (y : E), ‖f (Function.update X i x) - f (Function.update X i y)‖ ^ 2 ∂μ ∂μ ≤
          ∫ (x : E), G i (Function.update X i x) ∂μ) :
  (∫ (X : ι → E), ‖f X‖ ^ 2 ∂MeasureTheory.Measure.pi fun x => μ) ≤
    ‖∫ (X : ι → E), f X ∂MeasureTheory.Measure.pi fun x => μ‖ ^ 2 +
      ∑ i, ∫ (X : ι → E), G i X ∂MeasureTheory.Measure.pi fun x => μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hf : Measurable f`
- `hC : ∀ (X : ι → E), ‖f X‖ ≤ C`
- `hG : ∀ (i : ι), MeasureTheory.Integrable (G i) (MeasureTheory.Measure.pi fun x => μ)`
- `h : ∀ (i : ι), ∀ᵐ (X : ι → E) ∂MeasureTheory.Measure.pi fun x => μ, 1 / 2 * ∫ (x : E), ∫ (y : E), ‖f (Function.update X i x) - f (Function.update X i y)‖ ^ 2 ∂μ ∂μ ≤ ∫ (x : E), G i (Function.update X i x) ∂μ`

## B. A cube

### `PhyslibColdAtoms.DiluteGas.lineUnif`

The uniform distribution on `[0, ℓ]`.

```lean
abbrev PhyslibColdAtoms.DiluteGas.lineUnif (ℓ : ℝ) : MeasureTheory.Measure ℝ
```

Definition:

```lean
noncomputable abbrev lineUnif (ℓ : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc 0 ℓ)
```

### `PhyslibColdAtoms.DiluteGas.cube`

The cube of side `ℓ`.

```lean
def PhyslibColdAtoms.DiluteGas.cube (ℓ : ℝ) : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
def cube (ℓ : ℝ) : Set (Pos 3) := Set.univ.pi fun _ => Set.Icc 0 ℓ
```

### `PhyslibColdAtoms.DiluteGas.cubeUnif`

The uniform distribution of one atom in the cube.

```lean
abbrev PhyslibColdAtoms.DiluteGas.cubeUnif (ℓ : ℝ) :
  MeasureTheory.Measure (PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
noncomputable abbrev cubeUnif (ℓ : ℝ) : Measure (Pos 3) := Measure.pi fun _ : Fin 3 => lineUnif ℓ
```

### `PhyslibColdAtoms.DiluteGas.lineUnif_isProbability`

```lean
theorem PhyslibColdAtoms.DiluteGas.lineUnif_isProbability {ℓ : ℝ} (hℓ : 0 < ℓ) :
  MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.DiluteGas.lineUnif ℓ)
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.ae_lineUnif`

```lean
theorem PhyslibColdAtoms.DiluteGas.ae_lineUnif {ℓ : ℝ} :
  ∀ᵐ (x : ℝ) ∂PhyslibColdAtoms.DiluteGas.lineUnif ℓ, x ∈ Set.Icc 0 ℓ
```

### `PhyslibColdAtoms.DiluteGas.integral_lineUnif`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_lineUnif.{u_1} {ℓ : ℝ} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (hℓ : 0 < ℓ) (g : ℝ → F) :
  ∫ (x : ℝ), g x ∂PhyslibColdAtoms.DiluteGas.lineUnif ℓ = ℓ⁻¹ • ∫ (x : ℝ) in 0..ℓ, g x
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.isCompact_cube`

```lean
theorem PhyslibColdAtoms.DiluteGas.isCompact_cube {ℓ : ℝ} : IsCompact (PhyslibColdAtoms.DiluteGas.cube ℓ)
```

### `PhyslibColdAtoms.DiluteGas.measurableSet_cube`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurableSet_cube {ℓ : ℝ} :
  MeasurableSet (PhyslibColdAtoms.DiluteGas.cube ℓ)
```

### `PhyslibColdAtoms.DiluteGas.convex_cube`

```lean
theorem PhyslibColdAtoms.DiluteGas.convex_cube {ℓ : ℝ} : Convex ℝ (PhyslibColdAtoms.DiluteGas.cube ℓ)
```

### `PhyslibColdAtoms.DiluteGas.cubeUnif_isProbability`

```lean
theorem PhyslibColdAtoms.DiluteGas.cubeUnif_isProbability {ℓ : ℝ} (hℓ : 0 < ℓ) :
  MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.DiluteGas.cubeUnif ℓ)
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.norm_sub_sq_le_line`

On a line, two values of a function differ by at most `ℓ` times the root mean square slope.

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_sub_sq_le_line {ℓ : ℝ} (hℓ : 0 < ℓ) {f f' : ℝ → ℂ}
  (hf : ∀ (x : ℝ), HasDerivAt f (f' x) x) (hf' : Continuous f') {x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
  (hy : y ∈ Set.Icc 0 ℓ) :
  ‖f x - f y‖ ^ 2 ≤ ℓ ^ 2 * ∫ (z : ℝ), ‖f' z‖ ^ 2 ∂PhyslibColdAtoms.DiluteGas.lineUnif ℓ
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hf : ∀ (x : ℝ), HasDerivAt f (f' x) x`
- `hf' : Continuous f'`
- `hx : x ∈ Set.Icc 0 ℓ`
- `hy : y ∈ Set.Icc 0 ℓ`

### `PhyslibColdAtoms.DiluteGas.ae_pi_mem`

```lean
theorem PhyslibColdAtoms.DiluteGas.ae_pi_mem.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] {A : Set E}
  (h : ∀ᵐ (x : E) ∂μ, x ∈ A) :
  ∀ᵐ (X : ι → E) ∂MeasureTheory.Measure.pi fun x => μ, X ∈ Set.univ.pi fun x => A
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `h : ∀ᵐ (x : E) ∂μ, x ∈ A`

### `PhyslibColdAtoms.DiluteGas.ae_cubeUnif`

```lean
theorem PhyslibColdAtoms.DiluteGas.ae_cubeUnif {ℓ : ℝ} :
  ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ,
    x ∈ PhyslibColdAtoms.DiluteGas.cube ℓ
```

### `PhyslibColdAtoms.DiluteGas.integrable_of_continuous_pi`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_of_continuous_pi.{u_1, u_2} {ι : Type u_1} {E : Type u_2}
  [Fintype ι] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace (ι → E)]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {A : Set E}
  (hA : IsCompact A) (h : ∀ᵐ (x : E) ∂μ, x ∈ A) {g : (ι → E) → ℝ} (hg : Continuous g) :
  MeasureTheory.Integrable g (MeasureTheory.Measure.pi fun x => μ)
```

Hypotheses:

- `[OpensMeasurableSpace (ι → E)]`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hA : IsCompact A`
- `h : ∀ᵐ (x : E) ∂μ, x ∈ A`
- `hg : Continuous g`

### `PhyslibColdAtoms.DiluteGas.gap_step`

The gap from the kinetic energy of independent variables: a common step for the three coordinates
of an atom and for many atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.gap_step.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [DecidableEq ι] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace (ι → E)]
  {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {A : Set E}
  (hA : IsCompact A) (hAm : MeasurableSet A) (hμ : ∀ᵐ (x : E) ∂μ, x ∈ A) {f : (ι → E) → ℂ}
  (hf : Continuous f) {G : ι → (ι → E) → ℝ} (hG : ∀ (i : ι), Continuous (G i))
  (h :
    ∀ (i : ι) (X : ι → E),
      1 / 2 *
          ∫ (x : E), ∫ (y : E), ‖f (Function.update X i x) - f (Function.update X i y)‖ ^ 2 ∂μ ∂μ ≤
        ∫ (x : E), G i (Function.update X i x) ∂μ) :
  (∫ (X : ι → E), ‖f X‖ ^ 2 ∂MeasureTheory.Measure.pi fun x => μ) ≤
    ‖∫ (X : ι → E), f X ∂MeasureTheory.Measure.pi fun x => μ‖ ^ 2 +
      ∑ i, ∫ (X : ι → E), G i X ∂MeasureTheory.Measure.pi fun x => μ
```

Hypotheses:

- `[OpensMeasurableSpace (ι → E)]`
- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hA : IsCompact A`
- `hAm : MeasurableSet A`
- `hμ : ∀ᵐ (x : E) ∂μ, x ∈ A`
- `hf : Continuous f`
- `hG : ∀ (i : ι), Continuous (G i)`
- `h : ∀ (i : ι) (X : ι → E), 1 / 2 * ∫ (x : E), ∫ (y : E), ‖f (Function.update X i x) - f (Function.update X i y)‖ ^ 2 ∂μ ∂μ ≤ ∫ (x : E), G i (Function.update X i x) ∂μ`

### `PhyslibColdAtoms.DiluteGas.cube_gap_one`

One atom in the cube.

```lean
theorem PhyslibColdAtoms.DiluteGas.cube_gap_one {ℓ : ℝ} (hℓ : 0 < ℓ)
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hφ : ContDiff ℝ 1 φ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖φ x‖ ^ 2 ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ ≤
    ‖∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ‖ ^ 2 +
      ℓ ^ 2 / 2 *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.ManyAtoms.gradSq φ x ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hφ : ContDiff ℝ 1 φ`

### `PhyslibColdAtoms.DiluteGas.box_gap`

**The gap of the kinetic energy of `N` atoms in a cube**: `⟨|Ψ|²⟩ ≤ |⟨Ψ⟩|² + (ℓ²/2) ∑ᵢ ⟨|∇ᵢΨ|²⟩`,
with a factor that does not depend on `N`, and with no condition at the walls.

```lean
theorem PhyslibColdAtoms.DiluteGas.box_gap.{u_1} {ℓ : ℝ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (hℓ : 0 < ℓ) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) :
  (∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ‖Ψ X‖ ^ 2 ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) ≤
    ‖∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
            Ψ X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ‖ ^
        2 +
      ℓ ^ 2 / 2 *
        ∑ i,
          ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
            PhyslibColdAtoms.DiluteGas.gradAt i Ψ
              X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hΨ : ContDiff ℝ 1 Ψ`
