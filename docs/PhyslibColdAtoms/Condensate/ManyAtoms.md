# The Gross-Pitaevskii energy, from many atoms in one state

Module `PhyslibColdAtoms.Condensate.ManyAtoms`, source [`PhyslibColdAtoms/Condensate/ManyAtoms.lean`](../../../PhyslibColdAtoms/Condensate/ManyAtoms.lean).

## Overview

`N` identical bosons of mass `m` in a potential `V`, with a pair interaction `w(xᵢ - xⱼ)`, have the
energy

  `E[Ψ] = ∑ᵢ ∫ ((ħ²/2m)|∇ᵢΨ|² + V(xᵢ)|Ψ|²) + ½ ∑_{i≠j} ∫ w(xᵢ - xⱼ)|Ψ|²`.

If all atoms are in one state, `Ψ = ψ(x₁)⋯ψ(x_N)`, this file computes `E` without approximation, and
takes the range of `w` to zero.

## Key results

* `manyEnergy_product` : `E = N (∫ ((ħ²/2m)|∇ψ|² + V|ψ|²) + ((N-1)/2) ∬ w(x-y)|ψ(x)|²|ψ(y)|²)`.
  Each atom sees the `N - 1` others.
* `tendsto_pairEnergy` : shrinking the range at fixed `g = ∫ w` turns the double integral into
  `g ∫ |ψ|⁴`.
* `tendsto_manyEnergy` : so `E` tends to the Gross-Pitaevskii energy `∫ ((ħ²/2m)|∇φ|² + V|φ|² +
  ½g'|φ|⁴)` of `φ = √N ψ`, with `g' = g (N-1)/N`.
* `groundEnergy_le` : for `V, w ≥ 0`, the lowest energy of `N` atoms is at most that of the best
  product state.

## What is assumed

That all atoms share one state is an assumption about `Ψ` in this file. `groundEnergy_le` is the easy
half of its justification. The other half, that for many weakly interacting atoms no correlated state
does better to leading order, is stated here as `MeanFieldLimit` and proved in `MeanField` for bounded
interactions of a certain kind. Its counterpart for dilute gases in a trap with a short-range force is the
theorem of Lieb, Seiringer and Yngvason on the energy, which is proved in `DiluteGas.TrapLimit` for repulsive
forces of finite range, with the coupling `4πħ²a/m`.

The coupling found here is `g = ∫ w`. This is the Born value, not `4πħ²a/m` with the scattering
length `a`: a product state ignores that two atoms avoid each other at short distance, and for a
strong short-range force the two differ.

Integrals that diverge count as zero, as everywhere in Mathlib. `IsState` and `IsOneState` list the
finiteness conditions under which the energies mean what they say.

### `PhyslibColdAtoms.ManyAtoms.Pos`

A point in space, with `d` coordinates.

```lean
abbrev PhyslibColdAtoms.ManyAtoms.Pos (d : ℕ) : Type
```

Definition:

```lean
abbrev Pos (d : ℕ) := Fin d → ℝ
```

## A. Energies

### `PhyslibColdAtoms.ManyAtoms.partialD`

The derivative along axis `a`.

```lean
def PhyslibColdAtoms.ManyAtoms.partialD {d : ℕ} (a : Fin d) (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def partialD (a : Fin d) (f : Pos d → ℂ) (x : Pos d) : ℂ :=
  fderiv ℝ f x (Pi.single a 1)
```

### `PhyslibColdAtoms.ManyAtoms.gradSq`

`|∇ψ|²`.

```lean
def PhyslibColdAtoms.ManyAtoms.gradSq {d : ℕ} (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def gradSq (ψ : Pos d → ℂ) (x : Pos d) : ℝ := ∑ a, ‖partialD a ψ x‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.gradSqAt`

`|∇ᵢΨ|²`, the gradient with respect to the position of atom `i`.

```lean
def PhyslibColdAtoms.ManyAtoms.gradSqAt {d N : ℕ} (i : Fin N)
  (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ)
  (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def gradSqAt (i : Fin N) (Ψ : (Fin N → Pos d) → ℂ) (X : Fin N → Pos d) : ℝ :=
  gradSq (fun y => Ψ (Function.update X i y)) (X i)
```

### `PhyslibColdAtoms.ManyAtoms.manyEnergy`

Energy of the `N`-atom wave function `Ψ`.

```lean
def PhyslibColdAtoms.ManyAtoms.manyEnergy {d N : ℕ} (m : ℝ) (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def manyEnergy (m : ℝ) (V w : Pos d → ℝ) (Ψ : (Fin N → Pos d) → ℂ) : ℝ :=
  ∑ i, (ℏ ^ 2 / (2 * m) * ∫ X, gradSqAt i Ψ X) + ∑ i, (∫ X, V (X i) * ‖Ψ X‖ ^ 2) +
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, ∫ X, w (X i - X j) * ‖Ψ X‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.oneBody`

Kinetic and potential energy of one atom in the state `ψ`.

```lean
def PhyslibColdAtoms.ManyAtoms.oneBody {d : ℕ} (m : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def oneBody (m : ℝ) (V : Pos d → ℝ) (ψ : Pos d → ℂ) : ℝ :=
  ℏ ^ 2 / (2 * m) * (∫ x, gradSq ψ x) + ∫ x, V x * ‖ψ x‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.pairEnergy`

Interaction energy `∬ w(x - y)|ψ(x)|²|ψ(y)|²` of two atoms in the state `ψ`.

```lean
def PhyslibColdAtoms.ManyAtoms.pairEnergy {d : ℕ} (w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def pairEnergy (w : Pos d → ℝ) (ψ : Pos d → ℂ) : ℝ :=
  ∫ z : Pos d × Pos d, w (z.1 - z.2) * (‖ψ z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2)
```

### `PhyslibColdAtoms.ManyAtoms.gpEnergy`

The Gross-Pitaevskii energy `∫ ((ħ²/2m)|∇φ|² + V|φ|² + ½g|φ|⁴)`.

```lean
def PhyslibColdAtoms.ManyAtoms.gpEnergy {d : ℕ} (m g : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def gpEnergy (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) : ℝ :=
  oneBody m V φ + g / 2 * ∫ x, ‖φ x‖ ^ 4
```

### `PhyslibColdAtoms.ManyAtoms.product`

`N` atoms in the same state.

```lean
def PhyslibColdAtoms.ManyAtoms.product {d : ℕ} (N : ℕ) (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def product (N : ℕ) (ψ : Pos d → ℂ) (X : Fin N → Pos d) : ℂ := ∏ i, ψ (X i)
```

### `PhyslibColdAtoms.ManyAtoms.product_perm`

Exchanging atoms changes nothing: the product state is bosonic.

```lean
theorem PhyslibColdAtoms.ManyAtoms.product_perm {d N : ℕ} (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (σ : Equiv.Perm (Fin N)) (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.product N ψ (X ∘ ⇑σ) = PhyslibColdAtoms.ManyAtoms.product N ψ X
```

## B. Integrals over all atoms

### `PhyslibColdAtoms.ManyAtoms.pi_withDensity`

Independent atoms, each with density `r`, have the product density.

```lean
theorem PhyslibColdAtoms.ManyAtoms.pi_withDensity.{u_1, u_2} {E : Type u_1} {ι : Type u_2}
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] [Fintype ι]
  {r : E → NNReal} (hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ) :
  (MeasureTheory.Measure.pi fun x => μ.withDensity fun x => ↑(r x)) =
    (MeasureTheory.Measure.pi fun x => μ).withDensity fun X => ↑(∏ i, r (X i))
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ`

### `PhyslibColdAtoms.ManyAtoms.isProbabilityMeasure_withDensity`

```lean
theorem PhyslibColdAtoms.ManyAtoms.isProbabilityMeasure_withDensity.{u_1} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} {r : E → NNReal} (hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ)
  (h1 : ∫ (x : E), ↑(r x) ∂μ = 1) :
  MeasureTheory.IsProbabilityMeasure (μ.withDensity fun x => ↑(r x))
```

Hypotheses:

- `hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ`
- `h1 : ∫ (x : E), ↑(r x) ∂μ = 1`

### `PhyslibColdAtoms.ManyAtoms.map_pair`

Two different atoms are distributed as `r ⊗ r`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.map_pair.{u_1, u_2} {E : Type u_1} {ι : Type u_2} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] [Fintype ι] {r : E → NNReal}
  (hr : Measurable r) (hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ)
  (h1 : ∫ (x : E), ↑(r x) ∂μ = 1) [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
  MeasureTheory.Measure.map (fun X => (X i, X j))
      ((MeasureTheory.Measure.pi fun x => μ).withDensity fun X => ↑(∏ i, r (X i))) =
    (μ.prod μ).withDensity fun z => ↑(r z.1 * r z.2)
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `hr : Measurable r`
- `hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ`
- `h1 : ∫ (x : E), ↑(r x) ∂μ = 1`
- `hij : i ≠ j`

### `PhyslibColdAtoms.ManyAtoms.integral_pair`

A function of two atoms, averaged over all of them.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_pair.{u_1, u_2} {E : Type u_1} {ι : Type u_2}
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] [Fintype ι]
  {r : E → NNReal} (hr : Measurable r) (hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ)
  (h1 : ∫ (x : E), ↑(r x) ∂μ = 1) [DecidableEq ι] {i j : ι} (hij : i ≠ j) {F : E × E → ℝ}
  (hF : Measurable F) :
  (∫ (X : ι → E), F (X i, X j) * ∏ k, ↑(r (X k)) ∂MeasureTheory.Measure.pi fun x => μ) =
    ∫ (z : E × E), F z * (↑(r z.1) * ↑(r z.2)) ∂μ.prod μ
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `hr : Measurable r`
- `hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ`
- `h1 : ∫ (x : E), ↑(r x) ∂μ = 1`
- `hij : i ≠ j`
- `hF : Measurable F`

### `PhyslibColdAtoms.ManyAtoms.integrable_pair`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_pair.{u_1, u_2} {E : Type u_1} {ι : Type u_2}
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] [Fintype ι]
  {r : E → NNReal} (hr : Measurable r) (hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ)
  (h1 : ∫ (x : E), ↑(r x) ∂μ = 1) [DecidableEq ι] {i j : ι} (hij : i ≠ j) {F : E × E → ℝ}
  (hF : Measurable F)
  (hFi : MeasureTheory.Integrable (fun z => F z * (↑(r z.1) * ↑(r z.2))) (μ.prod μ)) :
  MeasureTheory.Integrable (fun X => F (X i, X j) * ∏ k, ↑(r (X k)))
    (MeasureTheory.Measure.pi fun x => μ)
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `hr : Measurable r`
- `hi : MeasureTheory.Integrable (fun x => ↑(r x)) μ`
- `h1 : ∫ (x : E), ↑(r x) ∂μ = 1`
- `hij : i ≠ j`
- `hF : Measurable F`
- `hFi : MeasureTheory.Integrable (fun z => F z * (↑(r z.1) * ↑(r z.2))) (μ.prod μ)`

### `PhyslibColdAtoms.ManyAtoms.mul_prod_erase'`

```lean
theorem PhyslibColdAtoms.ManyAtoms.mul_prod_erase'.{u_1, u_2} {E : Type u_1} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] (h ρ : E → ℝ) (i : ι) (X : ι → E) :
  h (X i) * ∏ j ∈ Finset.univ.erase i, ρ (X j) = ∏ j, (if j = i then h else ρ) (X j)
```

### `PhyslibColdAtoms.ManyAtoms.integral_one`

A function of one atom, averaged over all of them.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_one.{u_1, u_2} {E : Type u_1} {ι : Type u_2} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] [Fintype ι] [DecidableEq ι]
  {ρ : E → ℝ} (h1 : ∫ (x : E), ρ x ∂μ = 1) (h : E → ℝ) (i : ι) :
  (∫ (X : ι → E),
      h (X i) * ∏ j ∈ Finset.univ.erase i, ρ (X j) ∂MeasureTheory.Measure.pi fun x => μ) =
    ∫ (x : E), h x ∂μ
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `h1 : ∫ (x : E), ρ x ∂μ = 1`

### `PhyslibColdAtoms.ManyAtoms.integrable_one`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_one.{u_1, u_2} {E : Type u_1} {ι : Type u_2}
  [MeasurableSpace E] {μ : MeasureTheory.Measure E} [MeasureTheory.SigmaFinite μ] [Fintype ι]
  [DecidableEq ι] {ρ h : E → ℝ} (hρ : MeasureTheory.Integrable ρ μ)
  (hh : MeasureTheory.Integrable h μ) (i : ι) :
  MeasureTheory.Integrable (fun X => h (X i) * ∏ j ∈ Finset.univ.erase i, ρ (X j))
    (MeasureTheory.Measure.pi fun x => μ)
```

Hypotheses:

- `[MeasureTheory.SigmaFinite μ]`
- `hρ : MeasureTheory.Integrable ρ μ`
- `hh : MeasureTheory.Integrable h μ`

## C. The energy of a product state

### `PhyslibColdAtoms.ManyAtoms.norm_product_sq`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_product_sq {d N : ℕ} (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) :
  ‖PhyslibColdAtoms.ManyAtoms.product N ψ X‖ ^ 2 = ∏ i, ‖ψ (X i)‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.gradSqAt_product`

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSqAt_product {d N : ℕ} {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hψ : Differentiable ℝ ψ) (i : Fin N) (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.gradSqAt i (PhyslibColdAtoms.ManyAtoms.product N ψ) X =
    PhyslibColdAtoms.ManyAtoms.gradSq ψ (X i) * ∏ j ∈ Finset.univ.erase i, ‖ψ (X j)‖ ^ 2
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.ManyAtoms.measurable_nnnorm_sq`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurable_nnnorm_sq {d : ℕ} {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hψ : Differentiable ℝ ψ) : Measurable fun x => ‖ψ x‖₊ ^ 2
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.ManyAtoms.manyEnergy_product`

**Energy of `N` atoms in one state**, exactly: `N` times the energy of one atom, which sees the
`N - 1` others.

```lean
theorem PhyslibColdAtoms.ManyAtoms.manyEnergy_product {d N : ℕ} {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hψ : Differentiable ℝ ψ) (h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ^ 2 = 1) (m : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : Measurable w) :
  PhyslibColdAtoms.ManyAtoms.manyEnergy m V w (PhyslibColdAtoms.ManyAtoms.product N ψ) =
    ↑N *
      (PhyslibColdAtoms.ManyAtoms.oneBody m V ψ +
        (↑N - 1) / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w ψ)
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`
- `h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ^ 2 = 1`
- `hw : Measurable w`

## D. Short range

### `PhyslibColdAtoms.ManyAtoms.shortRange`

The interaction `w` with its range shrunk by `ε` and `∫ w` kept: `ε⁻ᵈ w(x/ε)`.

```lean
def PhyslibColdAtoms.ManyAtoms.shortRange {d : ℕ} (w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (ε : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def shortRange (w : Pos d → ℝ) (ε : ℝ) (x : Pos d) : ℝ := (ε ^ d)⁻¹ * w (ε⁻¹ • x)
```

### `PhyslibColdAtoms.ManyAtoms.integrable_shortRange`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_shortRange {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : MeasureTheory.Integrable w MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε) :
  MeasureTheory.Integrable (PhyslibColdAtoms.ManyAtoms.shortRange w ε) MeasureTheory.volume
```

Hypotheses:

- `hw : MeasureTheory.Integrable w MeasureTheory.volume`
- `hε : 0 < ε`

### `PhyslibColdAtoms.ManyAtoms.integral_shortRange`

Averaging a density with the shrunk interaction samples it at distances `εu`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_shortRange {d : ℕ} (w ρ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  {ε : ℝ} (hε : 0 < ε) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ∫ (y : PhyslibColdAtoms.ManyAtoms.Pos d),
      PhyslibColdAtoms.ManyAtoms.shortRange w ε (x - y) * ρ y =
    ∫ (u : PhyslibColdAtoms.ManyAtoms.Pos d), w u * ρ (x - ε • u)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.ManyAtoms.integrable_pairDensity`

The pair energy is finite for an integrable interaction and a bounded density.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_pairDensity {d : ℕ}
  {w ρ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : MeasureTheory.Integrable w MeasureTheory.volume) (hc : Continuous ρ)
  (hρ : MeasureTheory.Integrable ρ MeasureTheory.volume) {M : ℝ}
  (hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |ρ x| ≤ M) :
  MeasureTheory.Integrable (fun z => w (z.1 - z.2) * (ρ z.1 * ρ z.2)) MeasureTheory.volume
```

Hypotheses:

- `hw : MeasureTheory.Integrable w MeasureTheory.volume`
- `hc : Continuous ρ`
- `hρ : MeasureTheory.Integrable ρ MeasureTheory.volume`
- `hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |ρ x| ≤ M`

### `PhyslibColdAtoms.ManyAtoms.tendsto_shortRange`

**Short-range limit.** With `g = ∫ w` fixed and the range going to zero, the double integral over
the density becomes `g ∫ ρ²`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.tendsto_shortRange {d : ℕ} {w ρ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : MeasureTheory.Integrable w MeasureTheory.volume) (hc : Continuous ρ)
  (hρ : MeasureTheory.Integrable ρ MeasureTheory.volume) {M : ℝ}
  (hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |ρ x| ≤ M) :
  Filter.Tendsto
    (fun ε =>
      ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
        PhyslibColdAtoms.ManyAtoms.shortRange w ε (z.1 - z.2) * (ρ z.1 * ρ z.2))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), w x) *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ρ x ^ 2))
```

Hypotheses:

- `hw : MeasureTheory.Integrable w MeasureTheory.volume`
- `hc : Continuous ρ`
- `hρ : MeasureTheory.Integrable ρ MeasureTheory.volume`
- `hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |ρ x| ≤ M`

### `PhyslibColdAtoms.ManyAtoms.tendsto_pairEnergy`

```lean
theorem PhyslibColdAtoms.ManyAtoms.tendsto_pairEnergy {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : MeasureTheory.Integrable w MeasureTheory.volume) {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hc : Continuous ψ) (hi : MeasureTheory.Integrable (fun x => ‖ψ x‖ ^ 2) MeasureTheory.volume)
  {M : ℝ} (hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ≤ M) :
  Filter.Tendsto
    (fun ε => PhyslibColdAtoms.ManyAtoms.pairEnergy (PhyslibColdAtoms.ManyAtoms.shortRange w ε) ψ)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), w x) *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ^ 4))
```

Hypotheses:

- `hw : MeasureTheory.Integrable w MeasureTheory.volume`
- `hc : Continuous ψ`
- `hi : MeasureTheory.Integrable (fun x => ‖ψ x‖ ^ 2) MeasureTheory.volume`
- `hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ≤ M`

### `PhyslibColdAtoms.ManyAtoms.gpEnergy_sqrt_mul`

`√N ψ` is normalised to the number of atoms.

```lean
theorem PhyslibColdAtoms.ManyAtoms.gpEnergy_sqrt_mul {d : ℕ} {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hψ : Differentiable ℝ ψ) (m g : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (n : ℕ) :
  (PhyslibColdAtoms.ManyAtoms.gpEnergy m g V fun x => ↑√↑n * ψ x) =
    ↑n *
      (PhyslibColdAtoms.ManyAtoms.oneBody m V ψ +
        ↑n * g / 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ^ 4)
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.ManyAtoms.tendsto_manyEnergy`

**The Gross-Pitaevskii energy from many atoms.** `N` atoms in one state `ψ`, with an interaction
whose range goes to zero at fixed `g = ∫ w`: the energy tends to the Gross-Pitaevskii energy of
`√N ψ`, with coupling `g (N-1)/N` because no atom interacts with itself.

```lean
theorem PhyslibColdAtoms.ManyAtoms.tendsto_manyEnergy {d N : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) (hw : MeasureTheory.Integrable w MeasureTheory.volume)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hψ : Differentiable ℝ ψ)
  (h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ^ 2 = 1) {M : ℝ}
  (hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ≤ M) (hN : N ≠ 0) (m : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) :
  Filter.Tendsto
    (fun ε =>
      PhyslibColdAtoms.ManyAtoms.manyEnergy m V (PhyslibColdAtoms.ManyAtoms.shortRange w ε)
        (PhyslibColdAtoms.ManyAtoms.product N ψ))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      (PhyslibColdAtoms.ManyAtoms.gpEnergy m
        ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), w x) * ((↑N - 1) / ↑N)) V fun x => ↑√↑N * ψ x))
```

Hypotheses:

- `hwm : Measurable w`
- `hw : MeasureTheory.Integrable w MeasureTheory.volume`
- `hψ : Differentiable ℝ ψ`
- `h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ^ 2 = 1`
- `hM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ x‖ ≤ M`
- `hN : N ≠ 0`

## E. The lowest energy

### `PhyslibColdAtoms.ManyAtoms.IsState`

Wave functions of `N` bosons with a well-defined energy: symmetric, normalised, differentiable in
each atom, with finite kinetic, potential and interaction energy.

```lean
structure PhyslibColdAtoms.ManyAtoms.IsState {d N : ℕ} (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) : Prop
```

Definition:

```lean
structure IsState (V w : Pos d → ℝ) (Ψ : (Fin N → Pos d) → ℂ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X
  norm : ∫ X, ‖Ψ X‖ ^ 2 = 1
  diff : ∀ i X, Differentiable ℝ fun y => Ψ (Function.update X i y)
  kinetic : ∀ i, Integrable (gradSqAt i Ψ)
  potential : ∀ i, Integrable fun X => V (X i) * ‖Ψ X‖ ^ 2
  interaction : ∀ i j, i ≠ j → Integrable fun X => w (X i - X j) * ‖Ψ X‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.energies`

The energies that `N` atoms can have.

```lean
def PhyslibColdAtoms.ManyAtoms.energies {d : ℕ} (N : ℕ) (m : ℝ)
  (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) : Set ℝ
```

Definition:

```lean
def energies (N : ℕ) (m : ℝ) (V w : Pos d → ℝ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos d) → ℂ, IsState V w Ψ ∧ manyEnergy m V w Ψ = E}
```

### `PhyslibColdAtoms.ManyAtoms.groundEnergy`

The lowest energy of `N` atoms, as an infimum.

```lean
def PhyslibColdAtoms.ManyAtoms.groundEnergy {d : ℕ} (N : ℕ) (m : ℝ)
  (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def groundEnergy (N : ℕ) (m : ℝ) (V w : Pos d → ℝ) : ℝ := sInf (energies N m V w)
```

### `PhyslibColdAtoms.ManyAtoms.IsOneState`

One-atom states with a well-defined energy.

```lean
structure PhyslibColdAtoms.ManyAtoms.IsOneState {d : ℕ} (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : Prop
```

Definition:

```lean
structure IsOneState (V w : Pos d → ℝ) (ψ : Pos d → ℂ) : Prop where
  norm : ∫ x, ‖ψ x‖ ^ 2 = 1
  diff : Differentiable ℝ ψ
  kinetic : Integrable (gradSq ψ)
  potential : Integrable fun x => V x * ‖ψ x‖ ^ 2
  interaction : Integrable fun z : Pos d × Pos d => w (z.1 - z.2) * (‖ψ z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2)
```

### `PhyslibColdAtoms.ManyAtoms.IsOneState.integrable`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsOneState.integrable {d : ℕ}
  {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  MeasureTheory.Integrable (fun x => ‖ψ x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`

### `PhyslibColdAtoms.ManyAtoms.isState_product`

`N` atoms in one such state form a state of `N` bosons.

```lean
theorem PhyslibColdAtoms.ManyAtoms.isState_product {d N : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : Measurable w) {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  PhyslibColdAtoms.ManyAtoms.IsState V w (PhyslibColdAtoms.ManyAtoms.product N ψ)
```

Hypotheses:

- `hw : Measurable w`
- `h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`

### `PhyslibColdAtoms.ManyAtoms.gradSq_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSq_nonneg {d : ℕ} (ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : 0 ≤ PhyslibColdAtoms.ManyAtoms.gradSq ψ x
```

### `PhyslibColdAtoms.ManyAtoms.manyEnergy_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.manyEnergy_nonneg {d N : ℕ} {m : ℝ} (hm : 0 < m)
  {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hw : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x)
  (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) :
  0 ≤ PhyslibColdAtoms.ManyAtoms.manyEnergy m V w Ψ
```

Hypotheses:

- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hw : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x`

### `PhyslibColdAtoms.ManyAtoms.groundEnergy_le`

**The lowest energy is at most that of a condensate**: for every one-atom state `ψ`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.groundEnergy_le {d N : ℕ} {m : ℝ} (hm : 0 < m)
  {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hw : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x) (hwm : Measurable w)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  PhyslibColdAtoms.ManyAtoms.groundEnergy N m V w ≤
    ↑N *
      (PhyslibColdAtoms.ManyAtoms.oneBody m V ψ +
        (↑N - 1) / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w ψ)
```

Hypotheses:

- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hw : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x`
- `hwm : Measurable w`
- `h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`

### `PhyslibColdAtoms.ManyAtoms.MeanFieldLimit`

Mean-field limit: with an interaction `w/(N-1)`, weak enough that each atom feels a potential of
fixed size, the lowest energy per atom tends to the lowest energy of a condensate. `groundEnergy_le`
shows that it cannot end up higher. `ManyAtoms.meanFieldLimit` in `MeanField` proves the limit for `V ≥ 0`
and every `w` that is a difference of two interactions of positive type.

```lean
def PhyslibColdAtoms.ManyAtoms.MeanFieldLimit {d : ℕ} (m : ℝ)
  (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) : Prop
```

Definition:

```lean
def MeanFieldLimit (m : ℝ) (V w : Pos d → ℝ) : Prop :=
  Tendsto (fun N : ℕ => groundEnergy N m V (fun x => w x / (N - 1)) / N) atTop
    (𝓝 (sInf {E | ∃ ψ, IsOneState V w ψ ∧ oneBody m V ψ + 1 / 2 * pairEnergy w ψ = E}))
```

### `PhyslibColdAtoms.ManyAtoms.groundEnergy_div_le`

The proved half of `MeanFieldLimit`, for each number `N ≥ 2` of atoms.

```lean
theorem PhyslibColdAtoms.ManyAtoms.groundEnergy_div_le {d N : ℕ} {m : ℝ} (hm : 0 < m)
  {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hw : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x) (hwm : Measurable w) (hN : 2 ≤ N)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  (PhyslibColdAtoms.ManyAtoms.groundEnergy N m V fun x => w x / (↑N - 1)) / ↑N ≤
    PhyslibColdAtoms.ManyAtoms.oneBody m V ψ + 1 / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w ψ
```

Hypotheses:

- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hw : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ w x`
- `hwm : Measurable w`
- `hN : 2 ≤ N`
- `h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`
