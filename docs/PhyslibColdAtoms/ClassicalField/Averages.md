# How averages change in time

Module `PhyslibColdAtoms.ClassicalField.Averages`, source [`PhyslibColdAtoms/ClassicalField/Averages.lean`](../../../PhyslibColdAtoms/ClassicalField/Averages.lean).

## Overview

For `p = h e^{-U}/Z` and a solution `h`, the average of a quantity `A` changes at the rate given by the
average of `X₀A + ℒA`, with `ℒA = ∑ₖ Dₖ (Xₖ²A - (XₖU)(XₖA))` the effect of damping and noise.

## Key results

* `hasDerivAt_average` : `d/dt ⟨A⟩ = ⟨X₀A + ℒA⟩`.
* `average_const` : a quantity that neither the motion nor any noise changes keeps its average for ever.
  So noise that conserves the number of atoms, such as energy damping alone, never brings the number to
  its thermal distribution.
* `average_eq_of_eigen` : if `X₀A + ℒA = -r(A - a)` then `⟨A⟩ - a` falls exactly like `e^{-rt}`.

### `PhyslibColdAtoms.ClassicalField.integral_mul_relax`

`∫ A relax(h) e^{-U} = ∫ (X₀A + ℒA) h e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_mul_relax.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U A : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hA : Function.HasTemperateGrowth A) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
  (h0 : PhyslibColdAtoms.ClassicalField.PolyBound h)
  (h1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ h))
  (h2 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (fderiv ℝ h))) :
  ∫ (x : E), A x * M.relax U h x * Real.exp (-U x) ∂μ =
    ∫ (x : E),
      (PhyslibColdAtoms.ClassicalField.along M.stream A x + M.drift U A x) * h x *
        Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hA : Function.HasTemperateGrowth A`
- `hh : ContDiff ℝ 2 h`
- `h0 : PhyslibColdAtoms.ClassicalField.PolyBound h`
- `h1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ h)`
- `h2 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (fderiv ℝ h))`

### `PhyslibColdAtoms.ClassicalField.hasDerivAt_average`

**Change of an average**: `d/dt ∫ A h e^{-U} = ∫ (X₀A + ℒA) h e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.hasDerivAt_average.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U A : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hA : Function.HasTemperateGrowth A) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h) {t : ℝ} (ht : 0 < t) :
  HasDerivAt (fun s => ∫ (x : E), A x * h s x * Real.exp (-U x) ∂μ)
    (∫ (x : E),
      (PhyslibColdAtoms.ClassicalField.along M.stream A x + M.drift U A x) * h t x *
        Real.exp (-U x) ∂μ)
    t
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hA : Function.HasTemperateGrowth A`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.average_const`

**What no noise changes never thermalises**: if `A` has no slope along the motion and along every
direction of damping and noise, its average stays what it was. Energy damping alone keeps the number of
atoms, and with it the average of every function of that number.

```lean
theorem PhyslibColdAtoms.ClassicalField.average_const.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U A : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hA : Function.HasTemperateGrowth A)
  (h0 : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream A x = 0)
  (hk : ∀ (k : κ) (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) A x = 0) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  ∫ (x : E), A x * h s x * Real.exp (-U x) ∂μ = ∫ (x : E), A x * h t x * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hA : Function.HasTemperateGrowth A`
- `h0 : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream A x = 0`
- `hk : ∀ (k : κ) (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) A x = 0`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hs : 0 < s`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.average_eq_of_eigen`

**Exact exponential approach**: if `X₀A + ℒA = -r(A - a)`, then for a solution with total
probability one `⟨A⟩ₜ - a = e^{-r(t - s)}(⟨A⟩ₛ - a)`.

```lean
theorem PhyslibColdAtoms.ClassicalField.average_eq_of_eigen.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U A : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hA : Function.HasTemperateGrowth A) {r a : ℝ}
  (he :
    ∀ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream A x + M.drift U A x = -r * (A x - a))
  {h : ℝ → E → ℝ} (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h)
  (hm :
    ∀ (t : ℝ),
      0 < t → ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U)
  {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  (PhyslibColdAtoms.ClassicalField.mean μ U fun x => A x * h t x) - a =
    Real.exp (-(r * (t - s))) *
      ((PhyslibColdAtoms.ClassicalField.mean μ U fun x => A x * h s x) - a)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hA : Function.HasTemperateGrowth A`
- `he : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream A x + M.drift U A x = -r * (A x - a)`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hm : ∀ (t : ℝ), 0 < t → ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U`
- `hs : 0 < s`
- `ht : 0 < t`
