# Errors of a split time step

Module `PhyslibColdAtoms.Simulation.SplitStep`, source [`PhyslibColdAtoms/Simulation/SplitStep.lean`](../../../PhyslibColdAtoms/Simulation/SplitStep.lean).

## Overview

A simulation cannot follow all parts of the motion at once. It does one after the other, or it
draws the random events of a step at a rate that is frozen within each trial. This file bounds the
errors that this makes, with constants, for bounded linear generators: `A`, `B` in a complete
normed algebra. The generators of a classical field on finitely many modes, with its density held
fixed, and those of a random process with bounded rates are of this kind.

`x` stands for `h (‖A‖ + ‖B‖)`, a pure number.

## Key results

* `norm_strang_sub_exp_le` : one mirror-symmetric step
  `e^{hA/2} e^{hB} e^{hA/2}` is right up to `x³/3 · eˣ`.
* `norm_strang_pow_sub_le` : after `n` steps over a fixed time the error is at most
  `n · x³/3 · eˣ`, so of order `1/n²`, if the steps do not amplify (unitary steps, probabilities).
* `norm_lie_sub_le` : the one-sided step `e^{hA} e^{hB}` misses by `h²/2 (AB - BA)`, up to
  `x³/3 · eˣ`.
* `lie_pow_eq` : all the same, a run of one-sided steps is a run of symmetric ones, started and
  read half a step of `A` later. Its larger error does not build up.
* `norm_trials_sub_exp_le` : `M` trials with frozen rates against the exact process, `‖C‖²/(2M)`.
* `norm_trials_apply_sub_le` : the same for one observable `f`: only `C²f` counts, which for a
  quantity per atom need not grow with the number of atoms.
* `hasSum_poisson_trials` : the exact process is the one with a **random** number of trials, Poisson
  distributed with mean `M`. Frozen rates change the times of the events and nothing else.
* `normSq_rk4`, `rk4_normSq_lt` : the classical Runge-Kutta step of fourth order multiplies
  the number of atoms by `1 + z⁶(z² - 8)/576` for phase `z`. Hence there is loss for `0 < z² < 8`,
  growth for `z² > 8` and no change for `z = 0` or `z² = 8`.

## A. Products of exponentials to second order

### `PhyslibColdAtoms.Simulation.Jet`

`F = 1 + f₁ + f₂ + rest`, with `f₁`, `f₂` and the rest bounded by the terms of a number
`Φ = 1 + φ₁ + φ₂ + rest`.

```lean
structure PhyslibColdAtoms.Simulation.Jet.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] (F f₁ f₂ : 𝔸) (Φ φ₁ φ₂ : ℝ) :
  Prop
```

Definition:

```lean
structure Jet (F f₁ f₂ : 𝔸) (Φ φ₁ φ₂ : ℝ) : Prop where
  h₁ : ‖f₁‖ ≤ φ₁
  h₂ : ‖f₂‖ ≤ φ₂
  rest : ‖F - (1 + f₁ + f₂)‖ ≤ Φ - (1 + φ₁ + φ₂)
```

### `PhyslibColdAtoms.Simulation.Jet.norm_le`

```lean
theorem PhyslibColdAtoms.Simulation.Jet.norm_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] {F f₁ f₂ : 𝔸} {Φ φ₁ φ₂ : ℝ}
  (h : PhyslibColdAtoms.Simulation.Jet F f₁ f₂ Φ φ₁ φ₂) : ‖F‖ ≤ Φ
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `h : PhyslibColdAtoms.Simulation.Jet F f₁ f₂ Φ φ₁ φ₂`

### `PhyslibColdAtoms.Simulation.Jet.mul`

```lean
theorem PhyslibColdAtoms.Simulation.Jet.mul.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] {F G f₁ f₂ g₁ g₂ : 𝔸} {Φ Γ φ₁ φ₂ γ₁ γ₂ : ℝ}
  (hF : PhyslibColdAtoms.Simulation.Jet F f₁ f₂ Φ φ₁ φ₂)
  (hG : PhyslibColdAtoms.Simulation.Jet G g₁ g₂ Γ γ₁ γ₂) :
  PhyslibColdAtoms.Simulation.Jet (F * G) (f₁ + g₁) (f₂ + f₁ * g₁ + g₂) (Φ * Γ) (φ₁ + γ₁)
    (φ₂ + φ₁ * γ₁ + γ₂)
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `hF : PhyslibColdAtoms.Simulation.Jet F f₁ f₂ Φ φ₁ φ₂`
- `hG : PhyslibColdAtoms.Simulation.Jet G g₁ g₂ Γ γ₁ γ₂`

### `PhyslibColdAtoms.Simulation.Jet.norm_sub_le`

Two elements with the same terms up to second order.

```lean
theorem PhyslibColdAtoms.Simulation.Jet.norm_sub_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] {F G f₁ f₂ : 𝔸} {Φ φ₁ φ₂ : ℝ}
  (hF : PhyslibColdAtoms.Simulation.Jet F f₁ f₂ Φ φ₁ φ₂)
  (hG : PhyslibColdAtoms.Simulation.Jet G f₁ f₂ Φ φ₁ φ₂) : ‖F - G‖ ≤ 2 * (Φ - (1 + φ₁ + φ₂))
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `hF : PhyslibColdAtoms.Simulation.Jet F f₁ f₂ Φ φ₁ φ₂`
- `hG : PhyslibColdAtoms.Simulation.Jet G f₁ f₂ Φ φ₁ φ₂`

### `PhyslibColdAtoms.Simulation.norm_pow_sub_pow_le`

Errors of single steps add up, if the steps do not amplify.

```lean
theorem PhyslibColdAtoms.Simulation.norm_pow_sub_pow_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] {S E : 𝔸} (hS : ‖S‖ ≤ 1) (hE : ‖E‖ ≤ 1) (n : ℕ) :
  ‖S ^ n - E ^ n‖ ≤ ↑n * ‖S - E‖
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `hS : ‖S‖ ≤ 1`
- `hE : ‖E‖ ≤ 1`

### `PhyslibColdAtoms.Simulation.exp_add'`

Mathlib states the rules of the exponential for algebras over `ℚ`; these are over `ℝ`.

```lean
theorem PhyslibColdAtoms.Simulation.exp_add'.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] {X Y : 𝔸} (h : Commute X Y) :
  NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y
```

Hypotheses:

- `[CompleteSpace 𝔸]`
- `h : Commute X Y`

### `PhyslibColdAtoms.Simulation.exp_nsmul'`

```lean
theorem PhyslibColdAtoms.Simulation.exp_nsmul'.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] (n : ℕ) (X : 𝔸) : NormedSpace.exp (n • X) = NormedSpace.exp X ^ n
```

Hypotheses:

- `[CompleteSpace 𝔸]`

### `PhyslibColdAtoms.Simulation.norm_exp_sub_sum_le`

The exponential series from the term `m` on.

```lean
theorem PhyslibColdAtoms.Simulation.norm_exp_sub_sum_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] (X : 𝔸) (m : ℕ) :
  ‖NormedSpace.exp X - ∑ k ∈ Finset.range m, (↑k.factorial)⁻¹ • X ^ k‖ ≤
    Real.exp ‖X‖ - ∑ k ∈ Finset.range m, ‖X‖ ^ k / ↑k.factorial
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`

### `PhyslibColdAtoms.Simulation.jet_exp`

```lean
theorem PhyslibColdAtoms.Simulation.jet_exp.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸] (X : 𝔸) {c : ℝ} (hc : ‖X‖ ≤ c) :
  PhyslibColdAtoms.Simulation.Jet (NormedSpace.exp X) X (2⁻¹ • X ^ 2) (Real.exp c) c (c ^ 2 / 2)
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`
- `hc : ‖X‖ ≤ c`

### `PhyslibColdAtoms.Simulation.exp_rest_le`

`eˣ - 1 - x - x²/2 ≤ x³/6 · eˣ`.

```lean
theorem PhyslibColdAtoms.Simulation.exp_rest_le {x : ℝ} (hx : 0 ≤ x) :
  Real.exp x - (1 + x + x ^ 2 / 2) ≤ x ^ 3 / 6 * Real.exp x
```

Hypotheses:

- `hx : 0 ≤ x`

## B. The symmetric and the one-sided step

### `PhyslibColdAtoms.Simulation.strang`

Half a step of `A`, a step of `B`, half a step of `A`.

```lean
def PhyslibColdAtoms.Simulation.strang.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (A B : 𝔸)
  (h : ℝ) : 𝔸
```

Definition:

```lean
noncomputable def strang (A B : 𝔸) (h : ℝ) : 𝔸 :=
  exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A)
```

### `PhyslibColdAtoms.Simulation.lie`

A step of `A`, then one of `B`.

```lean
def PhyslibColdAtoms.Simulation.lie.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (A B : 𝔸)
  (h : ℝ) : 𝔸
```

Definition:

```lean
noncomputable def lie (A B : 𝔸) (h : ℝ) : 𝔸 := exp (h • A) * exp (h • B)
```

### `PhyslibColdAtoms.Simulation.norm_strang_sub_exp_le`

**Error of one symmetric step**, third order in its length.

```lean
theorem PhyslibColdAtoms.Simulation.norm_strang_sub_exp_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {h : ℝ} (hh : 0 ≤ h) :
  ‖PhyslibColdAtoms.Simulation.strang A B h - NormedSpace.exp (h • (A + B))‖ ≤
    (h * (‖A‖ + ‖B‖)) ^ 3 / 3 * Real.exp (h * (‖A‖ + ‖B‖))
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`
- `hh : 0 ≤ h`

### `PhyslibColdAtoms.Simulation.norm_strang_pow_sub_le`

**Error after `n` symmetric steps**: at most `n` times the error of one. Over the fixed time
`n h` it falls like `1/n²`.

```lean
theorem PhyslibColdAtoms.Simulation.norm_strang_pow_sub_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {h : ℝ} (hh : 0 ≤ h)
  (h1 : ‖PhyslibColdAtoms.Simulation.strang A B h‖ ≤ 1) (h2 : ‖NormedSpace.exp (h • (A + B))‖ ≤ 1)
  (n : ℕ) :
  ‖PhyslibColdAtoms.Simulation.strang A B h ^ n - NormedSpace.exp ((↑n * h) • (A + B))‖ ≤
    ↑n * ((h * (‖A‖ + ‖B‖)) ^ 3 / 3 * Real.exp (h * (‖A‖ + ‖B‖)))
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`
- `hh : 0 ≤ h`
- `h1 : ‖PhyslibColdAtoms.Simulation.strang A B h‖ ≤ 1`
- `h2 : ‖NormedSpace.exp (h • (A + B))‖ ≤ 1`

### `PhyslibColdAtoms.Simulation.norm_lie_sub_le`

**Error of one one-sided step**: `h²/2 (AB - BA)`, up to third order.

```lean
theorem PhyslibColdAtoms.Simulation.norm_lie_sub_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) {h : ℝ} (hh : 0 ≤ h) :
  ‖PhyslibColdAtoms.Simulation.lie A B h - NormedSpace.exp (h • (A + B)) -
        (h ^ 2 / 2) • (A * B - B * A)‖ ≤
    (h * (‖A‖ + ‖B‖)) ^ 3 / 3 * Real.exp (h * (‖A‖ + ‖B‖))
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`
- `hh : 0 ≤ h`

### `PhyslibColdAtoms.Simulation.lie_pow_eq`

**One-sided steps are symmetric steps, read off at another moment**: `n` of them equal `n`
symmetric ones between half a step of `A` at the start and its inverse at the end. So the larger
error of a one-sided step does not build up over a run.

```lean
theorem PhyslibColdAtoms.Simulation.lie_pow_eq.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (h : ℝ) (n : ℕ) :
  PhyslibColdAtoms.Simulation.lie A B h ^ n =
    NormedSpace.exp ((h / 2) • A) * PhyslibColdAtoms.Simulation.strang A B h ^ n *
      NormedSpace.exp (-((h / 2) • A))
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`

## C. Rates that are frozen within a trial

### `PhyslibColdAtoms.Simulation.norm_trials_sub_exp_le`

**`M` trials with frozen rates against the exact process.** `C` is the generator times the
length of the step, `1 + C/M` one trial. In a norm in which probabilities have norm at most one,
the error is at most `‖C‖²/(2M)`, up to a factor `e^{‖C‖/M}`.

```lean
theorem PhyslibColdAtoms.Simulation.norm_trials_sub_exp_le.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] (C : 𝔸) {M : ℕ} (hM : M ≠ 0)
  (h1 : ‖1 + (↑M)⁻¹ • C‖ ≤ 1) (h2 : ‖NormedSpace.exp ((↑M)⁻¹ • C)‖ ≤ 1) :
  ‖(1 + (↑M)⁻¹ • C) ^ M - NormedSpace.exp C‖ ≤ ‖C‖ ^ 2 / (2 * ↑M) * Real.exp (‖C‖ / ↑M)
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`
- `hM : M ≠ 0`
- `h1 : ‖1 + (↑M)⁻¹ • C‖ ≤ 1`
- `h2 : ‖NormedSpace.exp ((↑M)⁻¹ • C)‖ ≤ 1`

### `PhyslibColdAtoms.Simulation.hasSum_poisson_trials`

**Frozen rates only shift the times of the events.** The exact process over the step is a
mixture of `m = 0, 1, 2, …` trials with the weights `e^{-M} M^m/m!` of a Poisson law with mean
`M`; the simulation does exactly `M`.

```lean
theorem PhyslibColdAtoms.Simulation.hasSum_poisson_trials.{u_1} {𝔸 : Type u_1} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] (C : 𝔸) {M : ℕ} (hM : M ≠ 0) :
  HasSum (fun m => (Real.exp (-↑M) * ↑M ^ m / ↑m.factorial) • (1 + (↑M)⁻¹ • C) ^ m)
    (NormedSpace.exp C)
```

Hypotheses:

- `[NormOneClass 𝔸]`
- `[CompleteSpace 𝔸]`
- `hM : M ≠ 0`

### `PhyslibColdAtoms.Simulation.norm_trials_apply_sub_le`

**Frozen rates, for one observable.** `X` is the space of observables, `C` the generator times
the step. Only the size of `C² g` for `g = e^{jC/M} f` counts, `j < M`: how fast the *rate of
change* of the observable changes. For a quantity per atom this need not grow with the number of
atoms, though `‖C‖` does.

```lean
theorem PhyslibColdAtoms.Simulation.norm_trials_apply_sub_le.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] (C : X →L[ℝ] X) (f : X) {M : ℕ} (hM : M ≠ 0)
  {c : ℝ} (h1 : ‖1 + (↑M)⁻¹ • C‖ ≤ 1)
  (hc : ∀ j < M, ‖C (C ((NormedSpace.exp ((↑M)⁻¹ • C) ^ j) f))‖ ≤ c) :
  ‖((1 + (↑M)⁻¹ • C) ^ M) f - (NormedSpace.exp C) f‖ ≤ c / (2 * ↑M) * Real.exp (‖C‖ / ↑M)
```

Hypotheses:

- `[CompleteSpace X]`
- `[Nontrivial X]`
- `hM : M ≠ 0`
- `h1 : ‖1 + (↑M)⁻¹ • C‖ ≤ 1`
- `hc : ∀ j < M, ‖C (C ((NormedSpace.exp ((↑M)⁻¹ • C) ^ j) f))‖ ≤ c`

## D. The Runge-Kutta step and the number of atoms

### `PhyslibColdAtoms.Simulation.rk4`

One classical Runge-Kutta step of fourth order for `ċ = -i u c`, `z = u h`.

```lean
def PhyslibColdAtoms.Simulation.rk4 (z : ℝ) : ℂ
```

Definition:

```lean
noncomputable def rk4 (z : ℝ) : ℂ :=
  1 - Complex.I * z - z ^ 2 / 2 + Complex.I * z ^ 3 / 6 + z ^ 4 / 24
```

### `PhyslibColdAtoms.Simulation.rk4_stages`

The four stages of the step give this factor.

```lean
theorem PhyslibColdAtoms.Simulation.rk4_stages (z : ℝ) (c : ℂ) :
  have f := fun c => -(Complex.I * ↑z) * c;
  have k₁ := f c;
  have k₂ := f (c + k₁ / 2);
  have k₃ := f (c + k₂ / 2);
  have k₄ := f (c + k₃);
  c + (k₁ + 2 * k₂ + 2 * k₃ + k₄) / 6 = PhyslibColdAtoms.Simulation.rk4 z * c
```

### `PhyslibColdAtoms.Simulation.normSq_rk4`

**Atoms are not conserved**: `|R|² = 1 - z⁶/72 + z⁸/576`.

```lean
theorem PhyslibColdAtoms.Simulation.normSq_rk4 (z : ℝ) :
  Complex.normSq (PhyslibColdAtoms.Simulation.rk4 z) = 1 - z ^ 6 / 72 + z ^ 8 / 576
```

### `PhyslibColdAtoms.Simulation.rk4_normSq_lt`

The step loses atoms for `0 < z² < 8`.

```lean
theorem PhyslibColdAtoms.Simulation.rk4_normSq_lt {z : ℝ} (h0 : z ≠ 0) (h : z ^ 2 < 8) :
  Complex.normSq (PhyslibColdAtoms.Simulation.rk4 z) < 1
```

Hypotheses:

- `h0 : z ≠ 0`
- `h : z ^ 2 < 8`
