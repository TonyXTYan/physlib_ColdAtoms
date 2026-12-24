# Noise, damping and the thermal state

Module `PhyslibColdAtoms.ClassicalField.FokkerPlanck`, source [`PhyslibColdAtoms/ClassicalField/FokkerPlanck.lean`](../../../PhyslibColdAtoms/ClassicalField/FokkerPlanck.lean).

## Overview

A classical field `c` with energy `K` moves along a field `X₀` that keeps `K` (the projected
Gross-Pitaevskii equation), is damped along directions `Xₖ` with friction `Γₖ`, and is kicked along the
same directions by independent white noises of strength `Dₖ`:

  `dc = X₀ dt - ∑ₖ Γₖ (XₖK) Xₖ dt + ∑ₖ √(2Dₖ) Xₖ ∘ dWₖ`.

The density `p` of many such fields obeys the Fokker-Planck equation

  `∂ₜp = -X₀p + ∑ₖ Xₖ(Γₖ p XₖK + Dₖ Xₖp)`,

for fields `X₀, Xₖ` without divergence. Constant `Xₖ` (real and imaginary part of each mode) give the
simple growth form of the stochastic projected Gross-Pitaevskii equation, exchange of atoms with a
reservoir. `Xₖ` that depend on `c` and keep the number of atoms, `Xₖ = i P(uₖψ)` with real `uₖ`, give
its energy-damping (scattering) form.

## Key results

* `fokkerPlanck_gibbs` : at `Γₖ = Dₖ/kT` the Gibbs density does not change.
* `fokkerPlanck_gibbs_iff` : conversely, a Gibbs density that does not change needs `Γₖ = Dₖ/kT` in every
  direction in which the energy changes, provided no direction is overdamped while another is
  underdamped.
* `temperature_unique` : with one ratio `Γₖ/Dₖ = β'` for all `k`, the Gibbs density at `β` is stationary
  if and only if `β = β'`. **The ratio of friction to noise is the temperature.**
* `current_gibbs_iff` : with any ratios, no current flows along `Xₖ` if and only if `Γₖ = Dₖ/kT`.
* `fokkerPlanck_mul_gibbs` : in terms of `h = p/p_Gibbs` the equation is `∂ₜh = relax h`.
* `mean_along` : for any smooth field `Y`, `⟨YK⟩ = kT⟨div Y⟩` in the thermal state.

## What is assumed

The Fokker-Planck equation is the starting point. Mathlib has no stochastic integral yet, so its
derivation from the stochastic equation above is not proved here.

### `PhyslibColdAtoms.ClassicalField.Dynamics`

Motion, damping and noise of a classical field.

```lean
structure PhyslibColdAtoms.ClassicalField.Dynamics.{u_3, u_4} (κ : Type u_3) (E : Type u_4) :
  Type (max u_3 u_4)
```

Definition:

```lean
structure Dynamics (κ E : Type*) where
  /-- The motion without damping and noise. -/
  stream : E → E
  /-- The directions of damping and noise. -/
  dir : κ → E → E
  /-- Friction `Γₖ`. -/
  friction : κ → ℝ
  /-- Noise strength `Dₖ`. -/
  noise : κ → ℝ
```

### `PhyslibColdAtoms.ClassicalField.Dynamics.Regular`

The fields are smooth, grow at most like a power, have no divergence, and the motion without
damping keeps the energy `K`.

```lean
structure PhyslibColdAtoms.ClassicalField.Dynamics.Regular.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E)
  (K : E → ℝ) : Prop
```

Definition:

```lean
structure Dynamics.Regular (M : Dynamics κ E) (K : E → ℝ) : Prop where
  stream_growth : M.stream.HasTemperateGrowth
  stream_div : ∀ x, divergence M.stream x = 0
  stream_energy : ∀ x, along M.stream K x = 0
  dir_growth : ∀ k, (M.dir k).HasTemperateGrowth
  dir_div : ∀ k x, divergence (M.dir k) x = 0
```

### `PhyslibColdAtoms.ClassicalField.Dynamics.current`

The part of the probability current along `Xₖ` due to damping and noise, up to its sign.

```lean
def PhyslibColdAtoms.ClassicalField.Dynamics.current.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E)
  (K p : E → ℝ) (k : κ) (x : E) : ℝ
```

Definition:

```lean
noncomputable def Dynamics.current (M : Dynamics κ E) (K p : E → ℝ) (k : κ) (x : E) : ℝ :=
  M.friction k * p x * along (M.dir k) K x + M.noise k * along (M.dir k) p x
```

### `PhyslibColdAtoms.ClassicalField.Dynamics.fokkerPlanck`

Right-hand side of the Fokker-Planck equation, `-X₀p + ∑ₖ Xₖ(Γₖ p XₖK + Dₖ Xₖp)`.

```lean
def PhyslibColdAtoms.ClassicalField.Dynamics.fokkerPlanck.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) (K p : E → ℝ) (x : E) : ℝ
```

Definition:

```lean
noncomputable def Dynamics.fokkerPlanck (M : Dynamics κ E) (K p : E → ℝ) (x : E) : ℝ :=
  -along M.stream p x + ∑ k, along (M.dir k) (M.current K p k) x
```

### `PhyslibColdAtoms.ClassicalField.weight`

The unnormalised Gibbs density `e^{-βK}`, `β = 1/kT`.

```lean
def PhyslibColdAtoms.ClassicalField.weight.{u_1} {E : Type u_1} (β : ℝ) (K : E → ℝ) (x : E) : ℝ
```

Definition:

```lean
noncomputable def weight (β : ℝ) (K : E → ℝ) (x : E) : ℝ := exp (-(β * K x))
```

### `PhyslibColdAtoms.ClassicalField.weight_pos`

```lean
theorem PhyslibColdAtoms.ClassicalField.weight_pos.{u_1} {E : Type u_1} (β : ℝ) (K : E → ℝ) (x : E) :
  0 < PhyslibColdAtoms.ClassicalField.weight β K x
```

### `PhyslibColdAtoms.ClassicalField.differentiable_weight`

```lean
theorem PhyslibColdAtoms.ClassicalField.differentiable_weight.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K : E → ℝ} {β : ℝ} (hK : Differentiable ℝ K) :
  Differentiable ℝ (PhyslibColdAtoms.ClassicalField.weight β K)
```

Hypotheses:

- `hK : Differentiable ℝ K`

### `PhyslibColdAtoms.ClassicalField.along_weight`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_weight.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K : E → ℝ} {β : ℝ} {x : E} (X : E → E) (hK : DifferentiableAt ℝ K x) :
  PhyslibColdAtoms.ClassicalField.along X (PhyslibColdAtoms.ClassicalField.weight β K) x =
    -(β * PhyslibColdAtoms.ClassicalField.along X K x) *
      PhyslibColdAtoms.ClassicalField.weight β K x
```

Hypotheses:

- `hK : DifferentiableAt ℝ K x`

### `PhyslibColdAtoms.ClassicalField.current_gibbs`

In the Gibbs density the current along `Xₖ` is `(Γₖ - βDₖ) p XₖK`.

```lean
theorem PhyslibColdAtoms.ClassicalField.current_gibbs.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  {K : E → ℝ} {β : ℝ} {x : E} (k : κ) (hK : DifferentiableAt ℝ K x) :
  M.current K (PhyslibColdAtoms.ClassicalField.weight β K) k x =
    (M.friction k - β * M.noise k) *
      (PhyslibColdAtoms.ClassicalField.weight β K x *
        PhyslibColdAtoms.ClassicalField.along (M.dir k) K x)
```

Hypotheses:

- `hK : DifferentiableAt ℝ K x`

### `PhyslibColdAtoms.ClassicalField.current_gibbs_iff`

**No current along `Xₖ` in the thermal state if and only if `Γₖ = Dₖ/kT`**, for a direction in
which the energy changes somewhere.

```lean
theorem PhyslibColdAtoms.ClassicalField.current_gibbs_iff.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  {K : E → ℝ} {β : ℝ} (k : κ) (hK : Differentiable ℝ K)
  (hk : ∃ x, PhyslibColdAtoms.ClassicalField.along (M.dir k) K x ≠ 0) :
  (∀ (x : E), M.current K (PhyslibColdAtoms.ClassicalField.weight β K) k x = 0) ↔
    M.friction k = β * M.noise k
```

Hypotheses:

- `hK : Differentiable ℝ K`
- `hk : ∃ x, PhyslibColdAtoms.ClassicalField.along (M.dir k) K x ≠ 0`

### `PhyslibColdAtoms.ClassicalField.fokkerPlanck_weight`

```lean
theorem PhyslibColdAtoms.ClassicalField.fokkerPlanck_weight.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {K : E → ℝ} {β : ℝ} (hM : M.Regular K)
  (hK : Differentiable ℝ K)
  (hK2 :
    ∀ (k : κ),
      Differentiable ℝ fun x =>
        PhyslibColdAtoms.ClassicalField.weight β K x *
          PhyslibColdAtoms.ClassicalField.along (M.dir k) K x)
  (x : E) :
  M.fokkerPlanck K (PhyslibColdAtoms.ClassicalField.weight β K) x =
    ∑ k,
      (M.friction k - β * M.noise k) *
        PhyslibColdAtoms.ClassicalField.along (M.dir k)
          (fun x =>
            PhyslibColdAtoms.ClassicalField.weight β K x *
              PhyslibColdAtoms.ClassicalField.along (M.dir k) K x)
          x
```

Hypotheses:

- `hM : M.Regular K`
- `hK : Differentiable ℝ K`
- `hK2 : ∀ (k : κ), Differentiable ℝ fun x => PhyslibColdAtoms.ClassicalField.weight β K x * PhyslibColdAtoms.ClassicalField.along (M.dir k) K x`

### `PhyslibColdAtoms.ClassicalField.weight_eq`

```lean
theorem PhyslibColdAtoms.ClassicalField.weight_eq.{u_1} {E : Type u_1} (β : ℝ) (K : E → ℝ) :
  PhyslibColdAtoms.ClassicalField.weight β K = fun x => Real.exp (-(fun y => β * K y) x)
```

### `PhyslibColdAtoms.ClassicalField.temperate_of_confined`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_of_confined.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K : E → ℝ} {β : ℝ} (hβ : β ≠ 0)
  (hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x) : Function.HasTemperateGrowth K
```

Hypotheses:

- `hβ : β ≠ 0`
- `hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x`

### `PhyslibColdAtoms.ClassicalField.differentiable_weight_along`

```lean
theorem PhyslibColdAtoms.ClassicalField.differentiable_weight_along.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  {K : E → ℝ} {β : ℝ} (hM : M.Regular K) (hK : Function.HasTemperateGrowth K) (k : κ) :
  Differentiable ℝ fun x =>
    PhyslibColdAtoms.ClassicalField.weight β K x *
      PhyslibColdAtoms.ClassicalField.along (M.dir k) K x
```

Hypotheses:

- `hM : M.Regular K`
- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.fokkerPlanck_gibbs`

**The thermal state is stationary**: if `Γₖ = Dₖ/kT` for every direction, the Gibbs density solves
the Fokker-Planck equation without changing in time.

```lean
theorem PhyslibColdAtoms.ClassicalField.fokkerPlanck_gibbs.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {K : E → ℝ} {β : ℝ} (hM : M.Regular K)
  (hK : Function.HasTemperateGrowth K) (h : ∀ (k : κ), M.friction k = β * M.noise k) (x : E) :
  M.fokkerPlanck K (PhyslibColdAtoms.ClassicalField.weight β K) x = 0
```

Hypotheses:

- `hM : M.Regular K`
- `hK : Function.HasTemperateGrowth K`
- `h : ∀ (k : κ), M.friction k = β * M.noise k`

### `PhyslibColdAtoms.ClassicalField.integral_dissipation`

`∫ K Xₖ(p XₖK) = -∫ p (XₖK)²`.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_dissipation.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E}
  {K : E → ℝ} {β : ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] (hM : M.Regular K) (hβ : β ≠ 0)
  (hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x) (k : κ) :
  MeasureTheory.Integrable
      (fun x =>
        K x *
          PhyslibColdAtoms.ClassicalField.along (M.dir k)
            (fun x =>
              PhyslibColdAtoms.ClassicalField.weight β K x *
                PhyslibColdAtoms.ClassicalField.along (M.dir k) K x)
            x)
      μ ∧
    ∫ (x : E),
        K x *
          PhyslibColdAtoms.ClassicalField.along (M.dir k)
            (fun x =>
              PhyslibColdAtoms.ClassicalField.weight β K x *
                PhyslibColdAtoms.ClassicalField.along (M.dir k) K x)
            x ∂μ =
      -∫ (x : E),
          PhyslibColdAtoms.ClassicalField.along (M.dir k) K x ^ 2 *
            PhyslibColdAtoms.ClassicalField.weight β K x ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hM : M.Regular K`
- `hβ : β ≠ 0`
- `hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x`

### `PhyslibColdAtoms.ClassicalField.fokkerPlanck_gibbs_iff`

**Noise and damping must match.** If no direction has more noise than `Γₖ = Dₖ/kT` allows, the Gibbs
density is stationary only if `Γₖ = Dₖ/kT` in every direction in which the energy changes.

```lean
theorem PhyslibColdAtoms.ClassicalField.fokkerPlanck_gibbs_iff.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {K : E → ℝ} {β : ℝ} [FiniteDimensional ℝ E]
  (hM : M.Regular K) (hβ : β ≠ 0) (hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x)
  (hs : (∀ (k : κ), β * M.noise k ≤ M.friction k) ∨ ∀ (k : κ), M.friction k ≤ β * M.noise k) :
  (∀ (x : E), M.fokkerPlanck K (PhyslibColdAtoms.ClassicalField.weight β K) x = 0) ↔
    ∀ (k : κ),
      (∃ x, PhyslibColdAtoms.ClassicalField.along (M.dir k) K x ≠ 0) → M.friction k = β * M.noise k
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hM : M.Regular K`
- `hβ : β ≠ 0`
- `hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x`
- `hs : (∀ (k : κ), β * M.noise k ≤ M.friction k) ∨ ∀ (k : κ), M.friction k ≤ β * M.noise k`

### `PhyslibColdAtoms.ClassicalField.temperature_unique`

**The ratio of friction to noise is the temperature.** If `Γₖ = β'Dₖ` with the same `β'` for all
`k`, and there is noise in some direction in which the energy changes, then the Gibbs density at `β` is
stationary if and only if `β = β'`.

```lean
theorem PhyslibColdAtoms.ClassicalField.temperature_unique.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {K : E → ℝ} {β : ℝ} [FiniteDimensional ℝ E]
  (hM : M.Regular K) (hβ : β ≠ 0) (hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x)
  {β' : ℝ} (hΓ : ∀ (k : κ), M.friction k = β' * M.noise k) (hD : ∀ (k : κ), 0 ≤ M.noise k)
  (hne : ∃ k, 0 < M.noise k ∧ ∃ x, PhyslibColdAtoms.ClassicalField.along (M.dir k) K x ≠ 0) :
  (∀ (x : E), M.fokkerPlanck K (PhyslibColdAtoms.ClassicalField.weight β K) x = 0) ↔ β = β'
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hM : M.Regular K`
- `hβ : β ≠ 0`
- `hK : PhyslibColdAtoms.ClassicalField.Confined fun x => β * K x`
- `hΓ : ∀ (k : κ), M.friction k = β' * M.noise k`
- `hD : ∀ (k : κ), 0 ≤ M.noise k`
- `hne : ∃ k, 0 < M.noise k ∧ ∃ x, PhyslibColdAtoms.ClassicalField.along (M.dir k) K x ≠ 0`

## The ratio to the thermal state

### `PhyslibColdAtoms.ClassicalField.Dynamics.relax`

The equation for `h = p/p_Gibbs`: `-X₀h + ∑ₖ Dₖ (Xₖ²h - (XₖU)(Xₖh))`, with `U = K/kT`.

```lean
def PhyslibColdAtoms.ClassicalField.Dynamics.relax.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  (M : PhyslibColdAtoms.ClassicalField.Dynamics κ E) (U h : E → ℝ) (x : E) : ℝ
```

Definition:

```lean
noncomputable def Dynamics.relax (M : Dynamics κ E) (U h : E → ℝ) (x : E) : ℝ :=
  -along M.stream h x +
    ∑ k, M.noise k * (along (M.dir k) (along (M.dir k) h) x - along (M.dir k) U x * along (M.dir k) h x)
```

### `PhyslibColdAtoms.ClassicalField.fokkerPlanck_mul_gibbs`

With `Γₖ = Dₖ/kT` the Fokker-Planck equation for `p = h e^{-βK}` is `∂ₜh = relax h`.

```lean
theorem PhyslibColdAtoms.ClassicalField.fokkerPlanck_mul_gibbs.{u_1, u_2} {E : Type u_1} {κ : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {K : E → ℝ} {β : ℝ} (hM : M.Regular K)
  (hK : Function.HasTemperateGrowth K) (hΓ : ∀ (k : κ), M.friction k = β * M.noise k) {h : E → ℝ}
  (hh : ContDiff ℝ 2 h) (x : E) :
  M.fokkerPlanck K (fun y => h y * PhyslibColdAtoms.ClassicalField.weight β K y) x =
    M.relax (fun y => β * K y) h x * PhyslibColdAtoms.ClassicalField.weight β K x
```

Hypotheses:

- `hM : M.Regular K`
- `hK : Function.HasTemperateGrowth K`
- `hΓ : ∀ (k : κ), M.friction k = β * M.noise k`
- `hh : ContDiff ℝ 2 h`

## Averages in the thermal state

### `PhyslibColdAtoms.ClassicalField.mean`

The average of `f` in the state `e^{-U}/Z`.

```lean
def PhyslibColdAtoms.ClassicalField.mean.{u_1} {E : Type u_1} [MeasurableSpace E]
  (μ : MeasureTheory.Measure E) (U f : E → ℝ) : ℝ
```

Definition:

```lean
noncomputable def mean (μ : Measure E) (U f : E → ℝ) : ℝ :=
  (∫ x, f x * exp (-U x) ∂μ) / partition μ U
```

### `PhyslibColdAtoms.ClassicalField.mean_const`

```lean
theorem PhyslibColdAtoms.ClassicalField.mean_const.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {U : E → ℝ}
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (c : ℝ) :
  (PhyslibColdAtoms.ClassicalField.mean μ U fun x => c) = c
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`

### `PhyslibColdAtoms.ClassicalField.mean_const_mul`

```lean
theorem PhyslibColdAtoms.ClassicalField.mean_const_mul.{u_1} {E : Type u_1} [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} (U : E → ℝ) (a : ℝ) (f : E → ℝ) :
  (PhyslibColdAtoms.ClassicalField.mean μ U fun x => a * f x) =
    a * PhyslibColdAtoms.ClassicalField.mean μ U f
```

### `PhyslibColdAtoms.ClassicalField.mean_along`

**An exact thermometer**: for every smooth field `Y` on the space of states,
`⟨YU⟩ = ⟨div Y⟩`, that is `⟨YK⟩ = kT⟨div Y⟩`.

```lean
theorem PhyslibColdAtoms.ClassicalField.mean_along.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {U : E → ℝ}
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) {Y : E → E}
  (hY : Function.HasTemperateGrowth Y) :
  PhyslibColdAtoms.ClassicalField.mean μ U (PhyslibColdAtoms.ClassicalField.along Y U) =
    PhyslibColdAtoms.ClassicalField.mean μ U (PhyslibColdAtoms.ClassicalField.divergence Y)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hY : Function.HasTemperateGrowth Y`
