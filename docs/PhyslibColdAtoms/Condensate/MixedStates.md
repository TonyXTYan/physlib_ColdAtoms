# One state does at least as well as a mixture

Module `PhyslibColdAtoms.Condensate.MixedStates`, source [`PhyslibColdAtoms/Condensate/MixedStates.lean`](../../../PhyslibColdAtoms/Condensate/MixedStates.lean).

## Overview

The energy per atom of a condensate in the state `ψ`, with the interaction `w` shared among all atoms,
is the Hartree energy `∫ ((ħ²/2m)|∇ψ|² + V|ψ|²) + ½ ∬ w |ψ|²|ψ|²`.

Take atoms spread over several states `f₁, …, f_K`, with the density `ρ = ∑ₖ |fₖ|²`. The single state
`√ρ` has the same density, so the same potential and interaction energy, and it does not have more
kinetic energy: `|∇√ρ|² ≤ ∑ₖ |∇fₖ|²`. So a mixture is never below the best single state.

`√ρ` need not be differentiable where `ρ = 0`. The proof uses `√(ρ + δ²) - δ`, which is, and lets
`δ → 0`.

## Key results

* `gradSq_smoothRoot_le` : the kinetic energy of `√(∑ₖ |fₖ|² + δ²) - δ` is at most that of the `fₖ`.
* `mixture_ge` : if `e` is a lower bound for the Hartree energy of every state, it is one for every
  finite mixture.
* `mixture_ge_integral` : the same for a mixture over any probability space, by drawing `K → ∞`
  states from it.

## A. Waves of one atom, not normalised

### `PhyslibColdAtoms.ManyAtoms.IsWave`

Waves with a finite number of atoms, kinetic energy and potential energy.

```lean
structure PhyslibColdAtoms.ManyAtoms.IsWave {d : ℕ} (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : Prop
```

Definition:

```lean
structure IsWave (V : Pos d → ℝ) (f : Pos d → ℂ) : Prop where
  diff : Differentiable ℝ f
  density : Integrable fun x => ‖f x‖ ^ 2
  kinetic : Integrable (gradSq f)
  potential : Integrable fun x => V x * ‖f x‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.pairing`

Interaction energy `∬ w(x - y)|f(x)|²|g(y)|²` between two clouds.

```lean
def PhyslibColdAtoms.ManyAtoms.pairing {d : ℕ} (w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def pairing (w : Pos d → ℝ) (f g : Pos d → ℂ) : ℝ :=
  ∫ z : Pos d × Pos d, w (z.1 - z.2) * (‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2)
```

### `PhyslibColdAtoms.ManyAtoms.pairing_self`

```lean
theorem PhyslibColdAtoms.ManyAtoms.pairing_self {d : ℕ} (w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) :
  PhyslibColdAtoms.ManyAtoms.pairing w f f = PhyslibColdAtoms.ManyAtoms.pairEnergy w f
```

### `PhyslibColdAtoms.ManyAtoms.IsOneState.isWave`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsOneState.isWave {d : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  PhyslibColdAtoms.ManyAtoms.IsWave V ψ
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`

### `PhyslibColdAtoms.ManyAtoms.gradSq_const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSq_const_mul {d : ℕ} {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hf : Differentiable ℝ f) (c : ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun x => c * f x) x =
    ‖c‖ ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq f x
```

Hypotheses:

- `hf : Differentiable ℝ f`

### `PhyslibColdAtoms.ManyAtoms.norm_const_mul_sq`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_const_mul_sq {d : ℕ} {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (c : ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ‖c * f x‖ ^ 2 = ‖c‖ ^ 2 * ‖f x‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.oneBody_const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.oneBody_const_mul {d : ℕ} {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hf : Differentiable ℝ f) (m : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (c : ℂ) :
  (PhyslibColdAtoms.ManyAtoms.oneBody m V fun x => c * f x) =
    ‖c‖ ^ 2 * PhyslibColdAtoms.ManyAtoms.oneBody m V f
```

Hypotheses:

- `hf : Differentiable ℝ f`

### `PhyslibColdAtoms.ManyAtoms.pairing_const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.pairing_const_mul {d : ℕ} (w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (a b : ℂ) :
  (PhyslibColdAtoms.ManyAtoms.pairing w (fun x => a * f x) fun x => b * g x) =
    ‖a‖ ^ 2 * ‖b‖ ^ 2 * PhyslibColdAtoms.ManyAtoms.pairing w f g
```

### `PhyslibColdAtoms.ManyAtoms.IsWave.const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsWave.const_mul {d : ℕ} {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (h : PhyslibColdAtoms.ManyAtoms.IsWave V f) (c : ℂ) :
  PhyslibColdAtoms.ManyAtoms.IsWave V fun x => c * f x
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsWave V f`

### `PhyslibColdAtoms.ManyAtoms.oneBody_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.oneBody_nonneg {d : ℕ} {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : 0 ≤ PhyslibColdAtoms.ManyAtoms.oneBody m V f
```

Hypotheses:

- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`

### `PhyslibColdAtoms.ManyAtoms.integrable_pairing`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_pairing {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) {C : ℝ} (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C)
  {r s : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hr : MeasureTheory.Integrable r MeasureTheory.volume)
  (hs : MeasureTheory.Integrable s MeasureTheory.volume) :
  MeasureTheory.Integrable (fun z => w (z.1 - z.2) * (r z.1 * s z.2)) MeasureTheory.volume
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hr : MeasureTheory.Integrable r MeasureTheory.volume`
- `hs : MeasureTheory.Integrable s MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.abs_pairing_le`

```lean
theorem PhyslibColdAtoms.ManyAtoms.abs_pairing_le {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C)
  {f g : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hf : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) MeasureTheory.volume)
  (hg : MeasureTheory.Integrable (fun x => ‖g x‖ ^ 2) MeasureTheory.volume) :
  |PhyslibColdAtoms.ManyAtoms.pairing w f g| ≤
    C *
      ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖g x‖ ^ 2)
```

Hypotheses:

- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hf : MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) MeasureTheory.volume`
- `hg : MeasureTheory.Integrable (fun x => ‖g x‖ ^ 2) MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.IsHartreeBound`

`e` is a lower bound for the Hartree energy of every state of one atom.

```lean
def PhyslibColdAtoms.ManyAtoms.IsHartreeBound {d : ℕ} (m : ℝ)
  (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (e : ℝ) : Prop
```

Definition:

```lean
def IsHartreeBound (m : ℝ) (V w : Pos d → ℝ) (e : ℝ) : Prop :=
  ∀ ψ, IsOneState V w ψ → e ≤ oneBody m V ψ + 1 / 2 * pairEnergy w ψ
```

### `PhyslibColdAtoms.ManyAtoms.IsWave.isOneState`

A wave with `∫|ψ|² = 1` is a state.

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsWave.isOneState {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) {C : ℝ} (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsWave V f)
  (h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2 = 1) :
  PhyslibColdAtoms.ManyAtoms.IsOneState V w f
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `h : PhyslibColdAtoms.ManyAtoms.IsWave V f`
- `h1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2 = 1`

### `PhyslibColdAtoms.ManyAtoms.IsHartreeBound.wave`

The bound for a wave with any number of atoms.

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsHartreeBound.wave {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) {C : ℝ} (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) {m : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e)
  {f : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsWave V f) :
  e * (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) ^ 2 ≤
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f x‖ ^ 2) *
        PhyslibColdAtoms.ManyAtoms.oneBody m V f +
      1 / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w f
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e`
- `h : PhyslibColdAtoms.ManyAtoms.IsWave V f`

## B. The root of a density

### `PhyslibColdAtoms.ManyAtoms.smoothRoot`

`√(∑ₖ |fₖ|² + δ²) - δ`: differentiable, and close to `√(∑ₖ |fₖ|²)` for small `δ`.

```lean
def PhyslibColdAtoms.ManyAtoms.smoothRoot {d K : ℕ} (f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  («δ» : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def smoothRoot (f : Fin K → Pos d → ℂ) (δ : ℝ) (x : Pos d) : ℂ :=
  ((√(∑ k, ‖f k x‖ ^ 2 + δ ^ 2) - δ : ℝ) : ℂ)
```

### `PhyslibColdAtoms.ManyAtoms.norm_smoothRoot_sq`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_smoothRoot_sq {d K : ℕ}
  (f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) («δ» : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ‖PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ» x‖ ^ 2 = (√(∑ k, ‖f k x‖ ^ 2 + «δ» ^ 2) - «δ») ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.density_nonneg`

```lean
theorem PhyslibColdAtoms.ManyAtoms.density_nonneg {d K : ℕ}
  (f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  0 ≤ ∑ k, ‖f k x‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.norm_smoothRoot_sq_le`

```lean
theorem PhyslibColdAtoms.ManyAtoms.norm_smoothRoot_sq_le {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {«δ» : ℝ} (hδ : 0 < «δ»)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ‖PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ» x‖ ^ 2 ≤ ∑ k, ‖f k x‖ ^ 2
```

Hypotheses:

- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.ManyAtoms.hasFDerivAt_smoothRoot`

```lean
theorem PhyslibColdAtoms.ManyAtoms.hasFDerivAt_smoothRoot {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {«δ» : ℝ}
  (hf : ∀ (k : Fin K), Differentiable ℝ (f k)) (hδ : 0 < «δ»)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  HasFDerivAt (PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ»)
    (Complex.ofRealCLM ∘SL
      ((1 / (2 * √(∑ k, ‖f k x‖ ^ 2 + «δ» ^ 2))) •
        ∑ k, 2 • (innerSL ℝ) (f k x) ∘SL fderiv ℝ (f k) x))
    x
```

Hypotheses:

- `hf : ∀ (k : Fin K), Differentiable ℝ (f k)`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.ManyAtoms.gradSq_smoothRoot_le`

**The root of a density has the least kinetic energy.**

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSq_smoothRoot_le {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {«δ» : ℝ}
  (hf : ∀ (k : Fin K), Differentiable ℝ (f k)) (hδ : 0 < «δ»)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.gradSq (PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ») x ≤
    ∑ k, PhyslibColdAtoms.ManyAtoms.gradSq (f k) x
```

Hypotheses:

- `hf : ∀ (k : Fin K), Differentiable ℝ (f k)`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.ManyAtoms.continuous_density`

```lean
theorem PhyslibColdAtoms.ManyAtoms.continuous_density {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hf : ∀ (k : Fin K), Differentiable ℝ (f k)) :
  Continuous fun x => ∑ k, ‖f k x‖ ^ 2
```

Hypotheses:

- `hf : ∀ (k : Fin K), Differentiable ℝ (f k)`

### `PhyslibColdAtoms.ManyAtoms.continuous_smoothRoot`

```lean
theorem PhyslibColdAtoms.ManyAtoms.continuous_smoothRoot {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hf : ∀ (k : Fin K), Differentiable ℝ (f k))
  («δ» : ℝ) : Continuous (PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ»)
```

Hypotheses:

- `hf : ∀ (k : Fin K), Differentiable ℝ (f k)`

### `PhyslibColdAtoms.ManyAtoms.potential_smoothRoot`

A potential energy density, sampled with the smoothed density.

```lean
theorem PhyslibColdAtoms.ManyAtoms.potential_smoothRoot {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {«δ» : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hδ : 0 < «δ») (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  V x * ‖PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ» x‖ ^ 2 =
    (V x * ∑ k, ‖f k x‖ ^ 2) *
      (‖PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ» x‖ ^ 2 / ∑ k, ‖f k x‖ ^ 2)
```

Hypotheses:

- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.ManyAtoms.integrable_density`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_density {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)) :
  MeasureTheory.Integrable (fun x => ∑ k, ‖f k x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)`

### `PhyslibColdAtoms.ManyAtoms.integrable_potential_density`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_potential_density {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)) :
  MeasureTheory.Integrable (fun x => V x * ∑ k, ‖f k x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)`

### `PhyslibColdAtoms.ManyAtoms.isWave_smoothRoot`

```lean
theorem PhyslibColdAtoms.ManyAtoms.isWave_smoothRoot {d K : ℕ}
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {«δ» : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)) (hδ : 0 < «δ») :
  PhyslibColdAtoms.ManyAtoms.IsWave V (PhyslibColdAtoms.ManyAtoms.smoothRoot f «δ»)
```

Hypotheses:

- `hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.ManyAtoms.tendsto_smoothRoot`

```lean
theorem PhyslibColdAtoms.ManyAtoms.tendsto_smoothRoot {d K : ℕ}
  (f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  Filter.Tendsto (fun n => ‖PhyslibColdAtoms.ManyAtoms.smoothRoot f (1 / (↑n + 1)) x‖ ^ 2)
    Filter.atTop (nhds (∑ k, ‖f k x‖ ^ 2))
```

## C. Mixtures

### `PhyslibColdAtoms.ManyAtoms.le_average_of_samples`

A bound for the sum over any `K` samples is one for the average.

```lean
theorem PhyslibColdAtoms.ManyAtoms.le_average_of_samples.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {o : Ω → ℝ}
  (ho : MeasureTheory.Integrable o P) {F : Ω × Ω → ℝ} (hF : Measurable F) {C : ℝ}
  (hC : ∀ (z : Ω × Ω), |F z| ≤ C) {e : ℝ}
  (h :
    ∀ (K : ℕ),
      0 < K →
        ∀ᵐ (Y : Fin K → Ω) ∂MeasureTheory.Measure.pi fun x => P,
          e * ↑K ^ 2 ≤ ↑K * ∑ k, o (Y k) + 1 / 2 * ∑ k, ∑ l, F (Y k, Y l)) :
  e ≤ ∫ (Y : Ω), o Y ∂P + 1 / 2 * ∫ (z : Ω × Ω), F z ∂P.prod P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `ho : MeasureTheory.Integrable o P`
- `hF : Measurable F`
- `hC : ∀ (z : Ω × Ω), |F z| ≤ C`
- `h : ∀ (K : ℕ), 0 < K → ∀ᵐ (Y : Fin K → Ω) ∂MeasureTheory.Measure.pi fun x => P, e * ↑K ^ 2 ≤ ↑K * ∑ k, o (Y k) + 1 / 2 * ∑ k, ∑ l, F (Y k, Y l)`

### `PhyslibColdAtoms.ManyAtoms.mixture_ge`

**A finite mixture is not below the best state.** The `fₖ` need not be normalised: `∫|fₖ|²` is the
weight of the state.

```lean
theorem PhyslibColdAtoms.ManyAtoms.mixture_ge {d K : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) {C : ℝ} (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) {m : ℝ}
  (hm : 0 < m) {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e)
  {f : Fin K → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)) :
  e * (∑ k, ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f k x‖ ^ 2) ^ 2 ≤
    (∑ k, ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖f k x‖ ^ 2) *
        ∑ k, PhyslibColdAtoms.ManyAtoms.oneBody m V (f k) +
      1 / 2 * ∑ k, ∑ l, PhyslibColdAtoms.ManyAtoms.pairing w (f k) (f l)
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hm : 0 < m`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e`
- `hf : ∀ (k : Fin K), PhyslibColdAtoms.ManyAtoms.IsWave V (f k)`

### `PhyslibColdAtoms.ManyAtoms.mixture_ge_integral`

**A mixture over any probability space is not below the best state.**

```lean
theorem PhyslibColdAtoms.ManyAtoms.mixture_ge_integral.{u_1} {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hwm : Measurable w) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e) {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {ψ : Ω → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h1 :
    ∀ᵐ (Y : Ω) ∂P,
      PhyslibColdAtoms.ManyAtoms.IsWave V (ψ Y) ∧
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ Y x‖ ^ 2 = 1)
  (h2 :
    ∀ (Y : Ω),
      MeasureTheory.Integrable (fun x => ‖ψ Y x‖ ^ 2) MeasureTheory.volume ∧
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ Y x‖ ^ 2 ≤ 1)
  (ho : MeasureTheory.Integrable (fun Y => PhyslibColdAtoms.ManyAtoms.oneBody m V (ψ Y)) P)
  (hD : Measurable fun z => PhyslibColdAtoms.ManyAtoms.pairing w (ψ z.1) (ψ z.2)) :
  e ≤
    ∫ (Y : Ω), PhyslibColdAtoms.ManyAtoms.oneBody m V (ψ Y) ∂P +
      1 / 2 * ∫ (z : Ω × Ω), PhyslibColdAtoms.ManyAtoms.pairing w (ψ z.1) (ψ z.2) ∂P.prod P
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hm : 0 < m`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e`
- `[MeasureTheory.IsProbabilityMeasure P]`
- `h1 : ∀ᵐ (Y : Ω) ∂P, PhyslibColdAtoms.ManyAtoms.IsWave V (ψ Y) ∧ ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ Y x‖ ^ 2 = 1`
- `h2 : ∀ (Y : Ω), MeasureTheory.Integrable (fun x => ‖ψ Y x‖ ^ 2) MeasureTheory.volume ∧ ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ Y x‖ ^ 2 ≤ 1`
- `ho : MeasureTheory.Integrable (fun Y => PhyslibColdAtoms.ManyAtoms.oneBody m V (ψ Y)) P`
- `hD : Measurable fun z => PhyslibColdAtoms.ManyAtoms.pairing w (ψ z.1) (ψ z.2)`
