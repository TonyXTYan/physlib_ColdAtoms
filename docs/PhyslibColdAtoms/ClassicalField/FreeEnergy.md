# The free energy never rises

Module `PhyslibColdAtoms.ClassicalField.FreeEnergy`, source [`PhyslibColdAtoms/ClassicalField/FreeEnergy.lean`](../../../PhyslibColdAtoms/ClassicalField/FreeEnergy.lean).

## Overview

Let `p = h e^{-U}/Z` be a solution of the Fokker-Planck equation of `FokkerPlanck.lean` with
`Γₖ = Dₖ/kT`. The free energy `F = ⟨K⟩ - TS` exceeds its thermal value by `kT ∫ h log h e^{-U}/Z`.

## Key results

* `hasDerivAt_convex` : `d/dt ∫ φ(h) e^{-U} = -∑ₖ Dₖ ∫ φ''(h) (Xₖh)² e^{-U}` for any smooth `φ`. The motion
  `X₀` without damping drops out.
* `mass_conserved` : `φ(h) = h`, the total probability.
* `hasDerivAt_entropy`, `entropy_antitone` : `φ(h) = h log h`, the free energy.
* `eq_one_of_entropy_stationary` : it is at rest only in the thermal state, if the directions with noise
  span the space of states.
* `hasDerivAt_chiSq` : `φ(h) = (h - 1)²`, used for the rate in `Gap.lean`.
* `freeEnergy_eq` : the link to `⟨K⟩ - TS`.
* `klDiv_kernel_le` : the same for a simulation. Any random step, with any time step, that keeps the
  thermal state brings every distribution closer to it or leaves the distance as it is. No smoothness
  is assumed.

## What is assumed

`IsSolution`: `h` is twice continuously differentiable in `c`, solves the equation at every point, and
`h` and its first two derivatives grow at most like a power of `‖c‖`, near each time with the same
constants. That such a solution exists for given initial data is not proved in general; for modes
without interactions `OneMode.lean` gives it explicitly. For the free energy, `h > 0` and `log h` and its
derivative also grow at most like a power.

## A. Bounds near a time

### `PhyslibColdAtoms.ClassicalField.LocBound`

`f s` grows at most like a power of `‖x‖`, with the same constants for all `s` near `t`.

```lean
def PhyslibColdAtoms.ClassicalField.LocBound.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} [NormedAddCommGroup F] (t : ℝ) (f : ℝ → E → F) : Prop
```

Definition:

```lean
def LocBound (t : ℝ) (f : ℝ → E → F) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖f s x‖ ≤ C * (1 + ‖x‖) ^ k
```

### `PhyslibColdAtoms.ClassicalField.LocBound.at`

```lean
theorem PhyslibColdAtoms.ClassicalField.LocBound.at.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} [NormedAddCommGroup F] {t : ℝ} {f : ℝ → E → F}
  (h : PhyslibColdAtoms.ClassicalField.LocBound t f) :
  PhyslibColdAtoms.ClassicalField.PolyBound (f t)
```

Hypotheses:

- `h : PhyslibColdAtoms.ClassicalField.LocBound t f`

### `PhyslibColdAtoms.ClassicalField.PolyBound.loc`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.loc.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} [NormedAddCommGroup F] {t : ℝ} {f : E → F}
  (h : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun x => f
```

Hypotheses:

- `h : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.LocBound.of_le`

```lean
theorem PhyslibColdAtoms.ClassicalField.LocBound.of_le.{u_1, u_3, u_4} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} {G : Type u_4} [NormedAddCommGroup F] [NormedAddCommGroup G] {t : ℝ}
  {f : ℝ → E → F} {g : ℝ → E → G} (hg : PhyslibColdAtoms.ClassicalField.LocBound t g)
  (h : ∀ᶠ (s : ℝ) in nhds t, ∀ (x : E), ‖f s x‖ ≤ ‖g s x‖) :
  PhyslibColdAtoms.ClassicalField.LocBound t f
```

Hypotheses:

- `hg : PhyslibColdAtoms.ClassicalField.LocBound t g`
- `h : ∀ᶠ (s : ℝ) in nhds t, ∀ (x : E), ‖f s x‖ ≤ ‖g s x‖`

### `PhyslibColdAtoms.ClassicalField.LocBound.mul`

```lean
theorem PhyslibColdAtoms.ClassicalField.LocBound.mul.{u_1} {E : Type u_1} [NormedAddCommGroup E] {t : ℝ}
  {f g : ℝ → E → ℝ} (hf : PhyslibColdAtoms.ClassicalField.LocBound t f)
  (hg : PhyslibColdAtoms.ClassicalField.LocBound t g) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun s x => f s x * g s x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.LocBound t f`
- `hg : PhyslibColdAtoms.ClassicalField.LocBound t g`

### `PhyslibColdAtoms.ClassicalField.LocBound.norm`

```lean
theorem PhyslibColdAtoms.ClassicalField.LocBound.norm.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} [NormedAddCommGroup F] {t : ℝ} {f : ℝ → E → F}
  (hf : PhyslibColdAtoms.ClassicalField.LocBound t f) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun s x => ‖f s x‖
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.LocBound t f`

### `PhyslibColdAtoms.ClassicalField.LocBound.add`

```lean
theorem PhyslibColdAtoms.ClassicalField.LocBound.add.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} [NormedAddCommGroup F] {t : ℝ} {f g : ℝ → E → F}
  (hf : PhyslibColdAtoms.ClassicalField.LocBound t f)
  (hg : PhyslibColdAtoms.ClassicalField.LocBound t g) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun s x => f s x + g s x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.LocBound t f`
- `hg : PhyslibColdAtoms.ClassicalField.LocBound t g`

### `PhyslibColdAtoms.ClassicalField.LocBound.sum`

```lean
theorem PhyslibColdAtoms.ClassicalField.LocBound.sum.{u_1, u_3, u_5} {E : Type u_1} [NormedAddCommGroup E]
  {F : Type u_3} [NormedAddCommGroup F] {t : ℝ} {ι : Type u_5} {f : ι → ℝ → E → F} (s : Finset ι)
  (hf : ∀ i ∈ s, PhyslibColdAtoms.ClassicalField.LocBound t (f i)) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun r x => ∑ i ∈ s, f i r x
```

Hypotheses:

- `hf : ∀ i ∈ s, PhyslibColdAtoms.ClassicalField.LocBound t (f i)`

## B. Second derivatives along a field

### `PhyslibColdAtoms.ClassicalField.contDiff_along`

```lean
theorem PhyslibColdAtoms.ClassicalField.contDiff_along.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {h : E → ℝ} (hX : Function.HasTemperateGrowth X)
  (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (PhyslibColdAtoms.ClassicalField.along X h)
```

Hypotheses:

- `hX : Function.HasTemperateGrowth X`
- `hh : ContDiff ℝ 2 h`

### `PhyslibColdAtoms.ClassicalField.norm_along_le`

```lean
theorem PhyslibColdAtoms.ClassicalField.norm_along_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {h : E → ℝ} (x : E) :
  ‖PhyslibColdAtoms.ClassicalField.along X h x‖ ≤ ‖fderiv ℝ h x‖ * ‖X x‖
```

### `PhyslibColdAtoms.ClassicalField.norm_fderiv_along_le`

```lean
theorem PhyslibColdAtoms.ClassicalField.norm_fderiv_along_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {h : E → ℝ} (hX : Function.HasTemperateGrowth X)
  (hh : ContDiff ℝ 2 h) (x : E) :
  ‖fderiv ℝ (PhyslibColdAtoms.ClassicalField.along X h) x‖ ≤
    ‖fderiv ℝ (fderiv ℝ h) x‖ * ‖X x‖ + ‖fderiv ℝ h x‖ * ‖fderiv ℝ X x‖
```

Hypotheses:

- `hX : Function.HasTemperateGrowth X`
- `hh : ContDiff ℝ 2 h`

### `PhyslibColdAtoms.ClassicalField.polyBound_fderiv_along`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_fderiv_along.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {h : E → ℝ} (hX : Function.HasTemperateGrowth X)
  (hh : ContDiff ℝ 2 h) (h1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ h))
  (h2 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (fderiv ℝ h))) :
  PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (PhyslibColdAtoms.ClassicalField.along X h))
```

Hypotheses:

- `hX : Function.HasTemperateGrowth X`
- `hh : ContDiff ℝ 2 h`
- `h1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ h)`
- `h2 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (fderiv ℝ h))`

### `PhyslibColdAtoms.ClassicalField.IsSolution`

`h` solves `∂ₜh = relax h` for `t > 0`, is twice continuously differentiable, and is bounded with
its first two derivatives by a power of `‖x‖`, near each time with the same constants.

```lean
structure PhyslibColdAtoms.ClassicalField.IsSolution.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) (U : E → ℝ) (h : ℝ → E → ℝ) : Prop
```

Definition:

```lean
structure IsSolution (M : Dynamics κ E) (U : E → ℝ) (h : ℝ → E → ℝ) : Prop where
  smooth : ∀ t, 0 < t → ContDiff ℝ 2 (h t)
  eqn : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => h s x) (M.relax U (h t) x) t
  bound : ∀ t, 0 < t → LocBound t h
  bound₁ : ∀ t, 0 < t → LocBound t fun s => fderiv ℝ (h s)
  bound₂ : ∀ t, 0 < t → LocBound t fun s => fderiv ℝ (fderiv ℝ (h s))
```

### `PhyslibColdAtoms.ClassicalField.IsSolution.bound_relax`

The right-hand side of the equation is bounded in the same way.

```lean
theorem PhyslibColdAtoms.ClassicalField.IsSolution.bound_relax.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} (hM : M.Regular U)
  (hU : Function.HasTemperateGrowth U) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h) {t : ℝ} (ht : 0 < t) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun s => M.relax U (h s)
```

Hypotheses:

- `hM : M.Regular U`
- `hU : Function.HasTemperateGrowth U`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.integral_stream`

The motion without damping does not change averages of functions of the energy density.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_stream.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {f : E → ℝ}
  (hf : ContDiff ℝ 1 f) (hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)) :
  ∫ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream f x * Real.exp (-U x) ∂μ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hf : ContDiff ℝ 1 f`
- `hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)`

### `PhyslibColdAtoms.ClassicalField.integral_relax`

`∫ φ'(h) relax(h) e^{-U} = -∑ₖ Dₖ ∫ φ''(h) (Xₖh)² e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_relax.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {h : E → ℝ}
  (hh : ContDiff ℝ 2 h) (h1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ h))
  (h2 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (fderiv ℝ h))) {φ φ' φ'' : ℝ → ℝ}
  {J : Set ℝ} (d1 : ∀ y ∈ J, HasDerivAt φ (φ' y) y) (d2 : ∀ y ∈ J, HasDerivAt φ' (φ'' y) y)
  (hc : ContinuousOn φ'' J) (hJ : ∀ (x : E), h x ∈ J)
  (b0 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ (h x))
  (b1 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ' (h x))
  (b2 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ'' (h x) • fderiv ℝ h x) :
  ∫ (x : E), φ' (h x) * M.relax U h x * Real.exp (-U x) ∂μ =
    -∑ k,
        M.noise k *
          ∫ (x : E),
            φ'' (h x) * PhyslibColdAtoms.ClassicalField.along (M.dir k) h x ^ 2 * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hh : ContDiff ℝ 2 h`
- `h1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ h)`
- `h2 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ (fderiv ℝ h))`
- `d1 : ∀ y ∈ J, HasDerivAt φ (φ' y) y`
- `d2 : ∀ y ∈ J, HasDerivAt φ' (φ'' y) y`
- `hc : ContinuousOn φ'' J`
- `hJ : ∀ (x : E), h x ∈ J`
- `b0 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ (h x)`
- `b1 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ' (h x)`
- `b2 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ'' (h x) • fderiv ℝ h x`

### `PhyslibColdAtoms.ClassicalField.hasDerivAt_convex`

**Decay of `∫ φ(h) e^{-U}`**: the rate is `-∑ₖ Dₖ ∫ φ''(h) (Xₖh)² e^{-U}`, so it never grows for
convex `φ`.

```lean
theorem PhyslibColdAtoms.ClassicalField.hasDerivAt_convex.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h) {t : ℝ} (ht : 0 < t) {φ φ' φ'' : ℝ → ℝ}
  {J : Set ℝ} (d1 : ∀ y ∈ J, HasDerivAt φ (φ' y) y) (d2 : ∀ y ∈ J, HasDerivAt φ' (φ'' y) y)
  (hc : ContinuousOn φ'' J) (hJ : ∀ᶠ (s : ℝ) in nhds t, ∀ (x : E), h s x ∈ J)
  (b0 : PhyslibColdAtoms.ClassicalField.LocBound t fun s x => φ (h s x))
  (b1 : PhyslibColdAtoms.ClassicalField.LocBound t fun s x => φ' (h s x))
  (b2 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ'' (h t x) • fderiv ℝ (h t) x) :
  HasDerivAt (fun s => ∫ (x : E), φ (h s x) * Real.exp (-U x) ∂μ)
    (-∑ k,
        M.noise k *
          ∫ (x : E),
            φ'' (h t x) * PhyslibColdAtoms.ClassicalField.along (M.dir k) (h t) x ^ 2 *
              Real.exp (-U x) ∂μ)
    t
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `ht : 0 < t`
- `d1 : ∀ y ∈ J, HasDerivAt φ (φ' y) y`
- `d2 : ∀ y ∈ J, HasDerivAt φ' (φ'' y) y`
- `hc : ContinuousOn φ'' J`
- `hJ : ∀ᶠ (s : ℝ) in nhds t, ∀ (x : E), h s x ∈ J`
- `b0 : PhyslibColdAtoms.ClassicalField.LocBound t fun s x => φ (h s x)`
- `b1 : PhyslibColdAtoms.ClassicalField.LocBound t fun s x => φ' (h s x)`
- `b2 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => φ'' (h t x) • fderiv ℝ (h t) x`

### `PhyslibColdAtoms.ClassicalField.mass_conserved`

**The total probability is conserved.**

```lean
theorem PhyslibColdAtoms.ClassicalField.mass_conserved.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  ∫ (x : E), h s x * Real.exp (-U x) ∂μ = ∫ (x : E), h t x * Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hs : 0 < s`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.hasDerivAt_chiSq`

**Distance to the thermal state**, `∫ (h - 1)² e^{-U}`: it falls at the rate
`2 ∑ₖ Dₖ ∫ (Xₖh)² e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.hasDerivAt_chiSq.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h) {t : ℝ} (ht : 0 < t) :
  HasDerivAt (fun s => ∫ (x : E), (h s x - 1) ^ 2 * Real.exp (-U x) ∂μ)
    (-(2 *
        ∑ k,
          M.noise k *
            ∫ (x : E),
              PhyslibColdAtoms.ClassicalField.along (M.dir k) (h t) x ^ 2 * Real.exp (-U x) ∂μ))
    t
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `ht : 0 < t`

## C. The free energy

### `PhyslibColdAtoms.ClassicalField.IsPositive`

What is needed of `h` for the free energy: `h > 0`, and `log h` and its derivative grow at most like
a power.

```lean
structure PhyslibColdAtoms.ClassicalField.IsPositive.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (h : ℝ → E → ℝ) : Prop
```

Definition:

```lean
structure IsPositive (h : ℝ → E → ℝ) : Prop where
  pos : ∀ t, 0 < t → ∀ x, 0 < h t x
  bound_log : ∀ t, 0 < t → LocBound t fun s x => log (h s x)
  bound_log₁ : ∀ t, 0 < t → PolyBound fun x => (h t x)⁻¹ • fderiv ℝ (h t) x
```

### `PhyslibColdAtoms.ClassicalField.hasDerivAt_entropy`

**The free energy falls** at the rate `kT ∑ₖ Dₖ ∫ (Xₖh)²/h e^{-U}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.hasDerivAt_entropy.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h)
  (hp : PhyslibColdAtoms.ClassicalField.IsPositive h) {t : ℝ} (ht : 0 < t) :
  HasDerivAt (fun s => ∫ (x : E), h s x * Real.log (h s x) * Real.exp (-U x) ∂μ)
    (-∑ k,
        M.noise k *
          ∫ (x : E),
            (h t x)⁻¹ * PhyslibColdAtoms.ClassicalField.along (M.dir k) (h t) x ^ 2 *
              Real.exp (-U x) ∂μ)
    t
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hp : PhyslibColdAtoms.ClassicalField.IsPositive h`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.entropy_antitone`

**The free energy never rises** along a solution.

```lean
theorem PhyslibColdAtoms.ClassicalField.entropy_antitone.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hD : ∀ (k : κ), 0 ≤ M.noise k) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h)
  (hp : PhyslibColdAtoms.ClassicalField.IsPositive h) :
  AntitoneOn (fun s => ∫ (x : E), h s x * Real.log (h s x) * Real.exp (-U x) ∂μ) (Set.Ioi 0)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hD : ∀ (k : κ), 0 ≤ M.noise k`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hp : PhyslibColdAtoms.ClassicalField.IsPositive h`

### `PhyslibColdAtoms.ClassicalField.Dynamics.Spanning`

The directions with noise reach every state.

```lean
def PhyslibColdAtoms.ClassicalField.Dynamics.Spanning.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) : Prop
```

Definition:

```lean
def Dynamics.Spanning (M : Dynamics κ E) : Prop :=
  ∀ x, Submodule.span ℝ {v | ∃ k, 0 < M.noise k ∧ v = M.dir k x} = ⊤
```

### `PhyslibColdAtoms.ClassicalField.Dynamics.Spanning.const`

```lean
theorem PhyslibColdAtoms.ClassicalField.Dynamics.Spanning.const.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  (hs : M.Spanning) {f : E → ℝ} (hf : Differentiable ℝ f)
  (h :
    ∀ (k : κ), 0 < M.noise k → ∀ (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) f x = 0)
  (x y : E) : f x = f y
```

Hypotheses:

- `hs : M.Spanning`
- `hf : Differentiable ℝ f`
- `h : ∀ (k : κ), 0 < M.noise k → ∀ (x : E), PhyslibColdAtoms.ClassicalField.along (M.dir k) f x = 0`

### `PhyslibColdAtoms.ClassicalField.eq_one_of_entropy_stationary`

**Only the thermal state is at rest**: if the free energy stops falling at one time, then `h = 1`
there.

```lean
theorem PhyslibColdAtoms.ClassicalField.eq_one_of_entropy_stationary.{u_1, u_2} {E : Type u_1}
  {κ : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U : E → ℝ} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hM : M.Regular U)
  (hD : ∀ (k : κ), 0 ≤ M.noise k) (hs : M.Spanning) {h : ℝ → E → ℝ}
  (hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h)
  (hp : PhyslibColdAtoms.ClassicalField.IsPositive h) {t : ℝ} (ht : 0 < t)
  (hm : ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U)
  (h0 : deriv (fun s => ∫ (x : E), h s x * Real.log (h s x) * Real.exp (-U x) ∂μ) t = 0) (x : E) :
  h t x = 1
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hM : M.Regular U`
- `hD : ∀ (k : κ), 0 ≤ M.noise k`
- `hs : M.Spanning`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution M U h`
- `hp : PhyslibColdAtoms.ClassicalField.IsPositive h`
- `ht : 0 < t`
- `hm : ∫ (x : E), h t x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U`
- `h0 : deriv (fun s => ∫ (x : E), h s x * Real.log (h s x) * Real.exp (-U x) ∂μ) t = 0`

### `PhyslibColdAtoms.ClassicalField.freeEnergy_eq`

**Free energy and `h`**: for `p = h e^{-U}/Z` with total probability one, in units of `kT`,
`⟨U⟩ - S/k = ∫ h log h e^{-U}/Z - log Z`. So the first term on the right is the excess over the thermal
value `-log Z`.

```lean
theorem PhyslibColdAtoms.ClassicalField.freeEnergy_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) {h : E → ℝ} (hc : Continuous h)
  (hpos : ∀ (x : E), 0 < h x) (b0 : PhyslibColdAtoms.ClassicalField.PolyBound h)
  (b1 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => Real.log (h x))
  (hm : ∫ (x : E), h x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U) :
  have p := fun x => h x * Real.exp (-U x) / PhyslibColdAtoms.ClassicalField.partition μ U;
  ∫ (x : E), p x * U x ∂μ + ∫ (x : E), p x * Real.log (p x) ∂μ =
    (∫ (x : E), h x * Real.log (h x) * Real.exp (-U x) ∂μ) /
        PhyslibColdAtoms.ClassicalField.partition μ U -
      Real.log (PhyslibColdAtoms.ClassicalField.partition μ U)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hc : Continuous h`
- `hpos : ∀ (x : E), 0 < h x`
- `b0 : PhyslibColdAtoms.ClassicalField.PolyBound h`
- `b1 : PhyslibColdAtoms.ClassicalField.PolyBound fun x => Real.log (h x)`
- `hm : ∫ (x : E), h x * Real.exp (-U x) ∂μ = PhyslibColdAtoms.ClassicalField.partition μ U`

## D. Steps of a simulation

### `PhyslibColdAtoms.ClassicalField.klDiv_kernel_le`

**Any step that keeps the thermal state brings a distribution closer to it**, or leaves the distance
(relative entropy) as it is. The step may be any random map, exact or approximate, with any time step.

```lean
theorem PhyslibColdAtoms.ClassicalField.klDiv_kernel_le.{u_3} {S : Type u_3} [MeasurableSpace S]
  {ρ ν : MeasureTheory.Measure S} [MeasureTheory.IsFiniteMeasure ρ]
  [MeasureTheory.IsFiniteMeasure ν] (step : ProbabilityTheory.Kernel S S)
  [ProbabilityTheory.IsMarkovKernel step] (hρ : ρ.bind ⇑step = ρ) :
  InformationTheory.klDiv (ν.bind ⇑step) ρ ≤ InformationTheory.klDiv ν ρ
```

Hypotheses:

- `[MeasureTheory.IsFiniteMeasure ρ]`
- `[MeasureTheory.IsFiniteMeasure ν]`
- `[ProbabilityTheory.IsMarkovKernel step]`
- `hρ : ρ.bind ⇑step = ρ`

### `PhyslibColdAtoms.ClassicalField.klDiv_run_antitone`

The same for a whole run of steps, which may differ from each other.

```lean
theorem PhyslibColdAtoms.ClassicalField.klDiv_run_antitone.{u_3} {S : Type u_3} [MeasurableSpace S]
  {ρ : MeasureTheory.Measure S} [MeasureTheory.IsFiniteMeasure ρ]
  (step : ℕ → ProbabilityTheory.Kernel S S) [∀ (n : ℕ), ProbabilityTheory.IsMarkovKernel (step n)]
  (hρ : ∀ (n : ℕ), ρ.bind ⇑(step n) = ρ) (ν : ℕ → MeasureTheory.Measure S)
  [∀ (n : ℕ), MeasureTheory.IsFiniteMeasure (ν n)]
  (hν : ∀ (n : ℕ), ν (n + 1) = (ν n).bind ⇑(step n)) :
  Antitone fun n => InformationTheory.klDiv (ν n) ρ
```

Hypotheses:

- `[MeasureTheory.IsFiniteMeasure ρ]`
- `[∀ (n : ℕ), ProbabilityTheory.IsMarkovKernel (step n)]`
- `hρ : ∀ (n : ℕ), ρ.bind ⇑(step n) = ρ`
- `[∀ (n : ℕ), MeasureTheory.IsFiniteMeasure (ν n)]`
- `hν : ∀ (n : ℕ), ν (n + 1) = (ν n).bind ⇑(step n)`
