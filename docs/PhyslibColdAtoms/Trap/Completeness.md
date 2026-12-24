# Products of oscillator levels are complete in `d` dimensions

Module `PhyslibColdAtoms.Trap.Completeness`, source [`PhyslibColdAtoms/Trap/Completeness.lean`](../../../PhyslibColdAtoms/Trap/Completeness.lean).

## Overview

`d` oscillators, one along each axis, not necessarily equal. A square-integrable wave on `ℝᵈ` that is
orthogonal to every product `∏ᵢ ψ_{nᵢ}(xᵢ)` of their levels is zero.

## Key results

* `ae_zero_of_orthogonal` : one dimension, for any square-integrable wave. The starting point is
  Physlib's computation that the Fourier transform of `f e^{-x²/2ξ²}` vanishes; Fourier inversion is
  only used for smooth test functions, so Plancherel's theorem is not needed.
* `norm_integral_mul_sq_le` : `|∫ g f|² ≤ ∫ |g|² ∫ |f|²`.
* `memLp_prod` : a product of square-integrable functions of the separate coordinates is
  square integrable.
* `ae_zero_of_orthogonal_prod` : completeness of the products, by induction on the dimension.

## A. One dimension

### `PhyslibColdAtoms.ae_zero_of_orthogonal`

**Completeness in one dimension.** A square-integrable wave orthogonal to every level of the
oscillator is zero almost everywhere.

```lean
theorem PhyslibColdAtoms.ae_zero_of_orthogonal (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
  {f : ℝ → ℂ} (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
  (ho : ∀ (n : ℕ), ∫ (x : ℝ), Q.eigenfunction n x * f x = 0) : f =ᵐ[MeasureTheory.volume] 0
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`
- `ho : ∀ (n : ℕ), ∫ (x : ℝ), Q.eigenfunction n x * f x = 0`

## B. Square-integrable functions

### `PhyslibColdAtoms.norm_integral_mul_sq_le`

**Cauchy-Schwarz**: `|∫ g f|² ≤ ∫ |g|² ∫ |f|²`.

```lean
theorem PhyslibColdAtoms.norm_integral_mul_sq_le.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {g f : X → ℂ} (hg : MeasureTheory.MemLp g 2 ν)
  (hf : MeasureTheory.MemLp f 2 ν) :
  ‖∫ (x : X), g x * f x ∂ν‖ ^ 2 ≤ (∫ (x : X), ‖g x‖ ^ 2 ∂ν) * ∫ (x : X), ‖f x‖ ^ 2 ∂ν
```

Hypotheses:

- `hg : MeasureTheory.MemLp g 2 ν`
- `hf : MeasureTheory.MemLp f 2 ν`

### `PhyslibColdAtoms.memLp_prod`

A product of square-integrable functions of the separate coordinates is square integrable.

```lean
theorem PhyslibColdAtoms.memLp_prod {d : ℕ} {f : Fin d → ℝ → ℂ}
  (hf : ∀ (i : Fin d), MeasureTheory.MemLp (f i) 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (fun x => ∏ i, f i (x i)) 2 MeasureTheory.volume
```

Hypotheses:

- `hf : ∀ (i : Fin d), MeasureTheory.MemLp (f i) 2 MeasureTheory.volume`

## C. Any dimension

### `PhyslibColdAtoms.ae_zero_of_orthogonal_prod`

**Completeness in `d` dimensions.** A square-integrable wave on `ℝᵈ` orthogonal to every product
of one-dimensional levels is zero almost everywhere.

```lean
theorem PhyslibColdAtoms.ae_zero_of_orthogonal_prod {d : ℕ}
  (Q : Fin d → QuantumMechanics.OneDimension.HarmonicOscillator) {f : (Fin d → ℝ) → ℂ}
  (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume)
  (ho : ∀ (n : Fin d → ℕ), ∫ (x : Fin d → ℝ), (∏ i, (Q i).eigenfunction (n i) (x i)) * f x = 0) :
  f =ᵐ[MeasureTheory.volume] 0
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`
- `ho : ∀ (n : Fin d → ℕ), ∫ (x : Fin d → ℝ), (∏ i, (Q i).eigenfunction (n i) (x i)) * f x = 0`
