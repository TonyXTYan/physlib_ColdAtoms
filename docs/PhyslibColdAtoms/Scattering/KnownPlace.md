# An atom at a known place has a solution in any lasers

Module `PhyslibColdAtoms.Scattering.KnownPlace`, source [`PhyslibColdAtoms/Scattering/KnownPlace.lean`](../../../PhyslibColdAtoms/Scattering/KnownPlace.lean).

## Overview

For an atom at a known place the equation of motion is a differential equation for a matrix, one for each momentum. Its solution is a series: no step, one step, two steps between the states and so on. The term
with `n` steps is at most `(Ms)ⁿ/n!`, so the series converges, and its sum depends measurably on the momentum.

## Key results

* `Lasers.exists_turns` : **every set of regular lasers has its matrices**, for any number of states.
* `Lasers.Turns.norm_amplitudes_le` : **the lasers don't add atoms**: each column has at most the size one.

## Hypotheses

Those of `Lasers.Regular`, and strengths that are measurable and continuous from the right in time.

## A. The terms of the series

### `PhyslibColdAtoms.Scattering.Lasers.rate`

The rates between the states for an atom at the place `u κ`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.rate.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (u : S → S) (r : ℝ) (κ : S) (i k : ι) : ℂ
```

Definition:

```lean
noncomputable def rate (L : Lasers ι S) (u : S → S) (r : ℝ) (κ : S) (i k : ι) : ℂ := L.strength i k r * (L.profile i k (u κ) * ph (r * (L.energy i κ - L.energy k κ)))
```

### `PhyslibColdAtoms.Scattering.Lasers.step`

One more step from the amplitudes `F`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.step.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (u : S → S) (F : ℝ → S → ι → ι → ℂ) (r : ℝ) (κ : S)
  (i j : ι) : ℂ
```

Definition:

```lean
noncomputable def step (L : Lasers ι S) (u : S → S) (F : ℝ → S → ι → ι → ℂ) (r : ℝ) (κ : S) (i j : ι) : ℂ := ∑ k, L.rate u r κ i k * F r κ k j
```

### `PhyslibColdAtoms.Scattering.Lasers.steps`

**The amplitudes after `n` steps between the states.**

```lean
def PhyslibColdAtoms.Scattering.Lasers.steps.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (u : S → S) (σ₀ : ℝ) :
  ℕ → ℝ → S → ι → ι → ℂ
```

Definition:

```lean
noncomputable def steps (L : Lasers ι S) (u : S → S) (σ₀ : ℝ) : ℕ → ℝ → S → ι → ι → ℂ
  | 0, _, _, i, j => if i = j then 1 else 0
  | n + 1, s, κ, i, j => -Complex.I * ∫ r in σ₀..s, L.step u (L.steps u σ₀ n) r κ i j
```

### `PhyslibColdAtoms.Scattering.Lasers.norm_rate_le'`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_rate_le'.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ι : Type u_2} {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S}
  (hL : L.Regular A B) (hA : 0 ≤ A) (r : ℝ) (κ : S) (i k : ι) : ‖L.rate u r κ i k‖ ≤ A * B
```

Hypotheses:

- `hL : L.Regular A B`
- `hA : 0 ≤ A`

### `PhyslibColdAtoms.Scattering.Lasers.measurable_rate`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.measurable_rate.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {A B : ℝ} {u : S → S} (hL : L.Regular A B) (ms : ∀ (i j : ι), Measurable (L.strength i j))
  (cu : Measurable u) (i k : ι) : Measurable fun y => L.rate u y.2 y.1 i k
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`

### `PhyslibColdAtoms.Scattering.Lasers.measurable_step`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.measurable_step.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} (hL : L.Regular A B)
  (ms : ∀ (i j : ι), Measurable (L.strength i j)) (cu : Measurable u) {F : ℝ → S → ι → ι → ℂ}
  (mF : ∀ (i j : ι), Measurable fun y => F y.2 y.1 i j) (i j : ι) :
  Measurable fun y => L.step u F y.2 y.1 i j
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`
- `mF : ∀ (i j : ι), Measurable fun y => F y.2 y.1 i j`

### `PhyslibColdAtoms.Scattering.Lasers.measurable_step_time`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.measurable_step_time.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} (hL : L.Regular A B)
  (ms : ∀ (i j : ι), Measurable (L.strength i j)) (cu : Measurable u) {F : ℝ → S → ι → ι → ℂ}
  (κ : S) (mF : ∀ (i j : ι), Measurable fun r => F r κ i j) (i j : ι) :
  Measurable fun r => L.step u F r κ i j
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`
- `mF : ∀ (i j : ι), Measurable fun r => F r κ i j`

### `PhyslibColdAtoms.Scattering.Lasers.norm_step_le`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_step_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ι : Type u_2} [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S}
  (hL : L.Regular A B) (hA : 0 ≤ A) {F : ℝ → S → ι → ι → ℂ} {C r : ℝ} {κ : S} {j : ι}
  (h : ∀ (k : ι), ‖F r κ k j‖ ≤ C) (i : ι) : ‖L.step u F r κ i j‖ ≤ ↑(Fintype.card ι) * (A * B) * C
```

Hypotheses:

- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `h : ∀ (k : ι), ‖F r κ k j‖ ≤ C`

### `PhyslibColdAtoms.Scattering.Lasers.integrable_step`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.integrable_step.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} (hL : L.Regular A B)
  (hA : 0 ≤ A) (ms : ∀ (i j : ι), Measurable (L.strength i j)) (cu : Measurable u)
  {F : ℝ → S → ι → ι → ℂ} (κ : S) (cF : ∀ (i j : ι), Continuous fun r => F r κ i j) (i j : ι)
  (x y : ℝ) : IntervalIntegrable (fun r => L.step u F r κ i j) MeasureTheory.volume x y
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`
- `cF : ∀ (i j : ι), Continuous fun r => F r κ i j`

### `PhyslibColdAtoms.Scattering.Lasers.measurable_primitive`

An integral up to a time, as a function of this time and of the momentum.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.measurable_primitive.{u_1} {S : Type u_1} [MeasurableSpace S]
  {F : S × ℝ → ℂ} (mF : Measurable F) (σ₀ : ℝ) :
  Measurable fun y => ∫ (r : ℝ) in σ₀..y.2, F (y.1, r)
```

Hypotheses:

- `mF : Measurable F`

### `PhyslibColdAtoms.Scattering.Lasers.steps_measurable`

The terms are continuous in time and measurable.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.steps_measurable.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} {σ₀ : ℝ} (hL : L.Regular A B)
  (hA : 0 ≤ A) (ms : ∀ (i j : ι), Measurable (L.strength i j)) (cu : Measurable u) (n : ℕ) :
  (∀ (κ : S) (i j : ι), Continuous fun s => L.steps u σ₀ n s κ i j) ∧
    ∀ (i j : ι), Measurable fun y => L.steps u σ₀ n y.2 y.1 i j
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`

### `PhyslibColdAtoms.Scattering.Lasers.integral_factorial`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.integral_factorial (M σ₀ s : ℝ) (n : ℕ) :
  ∫ (r : ℝ) in σ₀..s, M * ((M * (r - σ₀)) ^ n / ↑n.factorial) =
    (M * (s - σ₀)) ^ (n + 1) / ↑(n + 1).factorial
```

### `PhyslibColdAtoms.Scattering.Lasers.norm_steps_le`

**`n` steps in a short time have a small amplitude.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_steps_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ}
  {u : S → S} {σ₀ : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A) (n : ℕ) (κ : S) (i j : ι) (s : ℝ) :
  σ₀ ≤ s → ‖L.steps u σ₀ n s κ i j‖ ≤ (↑(Fintype.card ι) * (A * B) * (s - σ₀)) ^ n / ↑n.factorial
```

Hypotheses:

- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `σ₀ ≤ s`

## B. Their sum

### `PhyslibColdAtoms.Scattering.Lasers.held`

The time, held inside the pulse.

```lean
def PhyslibColdAtoms.Scattering.Lasers.held (σ₀ σ₁ r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def held (σ₀ σ₁ r : ℝ) : ℝ := max σ₀ (min r σ₁)
```

### `PhyslibColdAtoms.Scattering.Lasers.held_mem`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.held_mem {σ₀ σ₁ : ℝ} (h : σ₀ ≤ σ₁) (r : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers.held σ₀ σ₁ r ∈ Set.Icc σ₀ σ₁
```

Hypotheses:

- `h : σ₀ ≤ σ₁`

### `PhyslibColdAtoms.Scattering.Lasers.held_eq`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.held_eq {σ₀ σ₁ r : ℝ} (hr : r ∈ Set.Icc σ₀ σ₁) :
  PhyslibColdAtoms.Scattering.Lasers.held σ₀ σ₁ r = r
```

Hypotheses:

- `hr : r ∈ Set.Icc σ₀ σ₁`

### `PhyslibColdAtoms.Scattering.Lasers.stepSize`

The size of the term with `n` steps.

```lean
def PhyslibColdAtoms.Scattering.Lasers.stepSize.{u_3} (ι : Type u_3) [Fintype ι] (A B σ₀ σ₁ : ℝ)
  (n : ℕ) : ℝ
```

Definition:

```lean
noncomputable def stepSize (ι : Type*) [Fintype ι] (A B σ₀ σ₁ : ℝ) (n : ℕ) : ℝ := (Fintype.card ι * (A * B) * (σ₁ - σ₀)) ^ n / n !
```

### `PhyslibColdAtoms.Scattering.Lasers.summable_stepSize`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.summable_stepSize.{u_2} {ι : Type u_2} [Fintype ι]
  {A B σ₀ σ₁ : ℝ} : Summable (PhyslibColdAtoms.Scattering.Lasers.stepSize ι A B σ₀ σ₁)
```

### `PhyslibColdAtoms.Scattering.Lasers.norm_steps_held_le`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_steps_held_le.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ}
  (hL : L.Regular A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (h01 : σ₀ ≤ σ₁) (n : ℕ) (κ : S) (i j : ι) (r : ℝ) :
  ‖L.steps u σ₀ n (PhyslibColdAtoms.Scattering.Lasers.held σ₀ σ₁ r) κ i j‖ ≤
    PhyslibColdAtoms.Scattering.Lasers.stepSize ι A B σ₀ σ₁ n
```

Hypotheses:

- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hB : 0 ≤ B`
- `h01 : σ₀ ≤ σ₁`

### `PhyslibColdAtoms.Scattering.Lasers.allSteps`

**The sum over all numbers of steps.**

```lean
def PhyslibColdAtoms.Scattering.Lasers.allSteps.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (u : S → S) (σ₀ σ₁ s : ℝ) (κ : S) :
  Matrix ι ι ℂ
```

Definition:

```lean
noncomputable def allSteps (L : Lasers ι S) (u : S → S) (σ₀ σ₁ : ℝ) (s : ℝ) (κ : S) : Matrix ι ι ℂ := Matrix.of fun i j => ∑' n, L.steps u σ₀ n (held σ₀ σ₁ s) κ i j
```

### `PhyslibColdAtoms.Scattering.Lasers.allSteps_props`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.allSteps_props.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ}
  (hL : L.Regular A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (ms : ∀ (i j : ι), Measurable (L.strength i j))
  (cu : Measurable u) (h01 : σ₀ ≤ σ₁) :
  (∀ (κ : S) (i j : ι), Continuous fun s => L.allSteps u σ₀ σ₁ s κ i j) ∧
    (∀ (s : ℝ) (κ : S) (i j : ι),
        ‖L.allSteps u σ₀ σ₁ s κ i j‖ ≤
          ∑' (n : ℕ), PhyslibColdAtoms.Scattering.Lasers.stepSize ι A B σ₀ σ₁ n) ∧
      ∀ (s : ℝ) (i j : ι), Measurable fun κ => L.allSteps u σ₀ σ₁ s κ i j
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hB : 0 ≤ B`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`
- `h01 : σ₀ ≤ σ₁`

### `PhyslibColdAtoms.Scattering.Lasers.allSteps_eq`

The sum of the series solves the equation for the integral.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.allSteps_eq.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ}
  (hL : L.Regular A B) (hA : 0 ≤ A) (hB : 0 ≤ B) (ms : ∀ (i j : ι), Measurable (L.strength i j))
  (cu : Measurable u) (h01 : σ₀ ≤ σ₁) (κ : S) (i j : ι) {s : ℝ} (hs : s ∈ Set.Icc σ₀ σ₁) :
  L.allSteps u σ₀ σ₁ s κ i j =
    (if i = j then 1 else 0) +
      -Complex.I * ∫ (r : ℝ) in σ₀..s, L.step u (L.allSteps u σ₀ σ₁) r κ i j
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hB : 0 ≤ B`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `cu : Measurable u`
- `h01 : σ₀ ≤ σ₁`
- `hs : s ∈ Set.Icc σ₀ σ₁`

### `PhyslibColdAtoms.Scattering.Lasers.exists_turns`

**Every set of regular lasers has its matrices** for an atom at a known place.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.exists_turns.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ}
  (hL : L.Regular A B) (hA : 0 ≤ A) (ms : ∀ (i j : ι), Measurable (L.strength i j))
  (rs : ∀ (i j : ι) (s : ℝ), ContinuousWithinAt (L.strength i j) (Set.Ici s) s) (cu : Measurable u)
  (h01 : σ₀ ≤ σ₁) : ∃ W, L.Turns u σ₀ σ₁ W ∧ ∀ (κ : S), W σ₀ κ = 1
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `ms : ∀ (i j : ι), Measurable (L.strength i j)`
- `rs : ∀ (i j : ι) (s : ℝ), ContinuousWithinAt (L.strength i j) (Set.Ici s) s`
- `cu : Measurable u`
- `h01 : σ₀ ≤ σ₁`

## C. The size of the amplitudes

### `PhyslibColdAtoms.Scattering.norm_le_of_turn_add`

**How far a second push takes a vector.** The first part `p` of the rate only turns `f`, and the second part `e` is at most `c`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_le_of_turn_add.{u_3} {E : Type u_3} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {f p e : ℝ → E} {s₀ s₁ c : ℝ} (hs : s₀ ≤ s₁)
  (cf : ContinuousOn f (Set.Icc s₀ s₁)) (c0 : 0 ≤ c)
  (df : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt f (p s + e s) (Set.Ici s) s)
  (turn : ∀ s ∈ Set.Ico s₀ s₁, (inner ℂ (f s) (p s)).re = 0) (he : ∀ s ∈ Set.Ico s₀ s₁, ‖e s‖ ≤ c) :
  ‖f s₁‖ ≤ ‖f s₀‖ + (s₁ - s₀) * c
```

Hypotheses:

- `hs : s₀ ≤ s₁`
- `cf : ContinuousOn f (Set.Icc s₀ s₁)`
- `c0 : 0 ≤ c`
- `df : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt f (p s + e s) (Set.Ici s) s`
- `turn : ∀ s ∈ Set.Ico s₀ s₁, (inner ℂ (f s) (p s)).re = 0`
- `he : ∀ s ∈ Set.Ico s₀ s₁, ‖e s‖ ≤ c`

### `PhyslibColdAtoms.Scattering.re_inner_hermitian`

A Hermitian matrix of rates only turns a vector.

```lean
theorem PhyslibColdAtoms.Scattering.re_inner_hermitian.{u_2} {ι : Type u_2} [Fintype ι] {H : ι → ι → ℂ}
  (sym : ∀ (i k : ι), (starRingEnd ℂ) (H i k) = H k i) (x : EuclideanSpace ℂ ι) :
  (inner ℂ x (WithLp.toLp 2 fun i => -Complex.I * ∑ k, H i k * x.ofLp k)).re = 0
```

Hypotheses:

- `sym : ∀ (i k : ι), (starRingEnd ℂ) (H i k) = H k i`

### `PhyslibColdAtoms.Scattering.Lasers.turnRate`

What the lasers do to the amplitudes of an atom at the place `u κ`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.turnRate.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (u : S → S) (r : ℝ) (κ : S)
  (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι
```

Definition:

```lean
noncomputable def turnRate (u : S → S) (r : ℝ) (κ : S) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => -Complex.I * ∑ k, L.rate u r κ i k * x k
```

### `PhyslibColdAtoms.Scattering.Lasers.re_inner_turnRate`

They only turn them.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.re_inner_turnRate.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} (hH : L.Hermitian) (u : S → S) (r : ℝ)
  (κ : S) (x : EuclideanSpace ℂ ι) : (inner ℂ x (L.turnRate u r κ x)).re = 0
```

Hypotheses:

- `hH : L.Hermitian`

### `PhyslibColdAtoms.Scattering.Lasers.amplitudes`

**A column of the matrix**: the amplitudes of an atom that starts in the state `b`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.amplitudes.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  (W : ℝ → S → Matrix ι ι ℂ) (κ : S) (b : ι) (s : ℝ) : EuclideanSpace ℂ ι
```

Definition:

```lean
noncomputable def amplitudes (W : ℝ → S → Matrix ι ι ℂ) (κ : S) (b : ι) (s : ℝ) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => W s κ i b
```

### `PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_amplitudes`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_amplitudes.{u_1, u_2} {S : Type u_1}
  [MeasurableSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}
  (h : L.Turns u σ₀ σ₁ W) (κ : S) (b : ι) :
  ContinuousOn (PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ b) (Set.Icc σ₀ σ₁)
```

Hypotheses:

- `h : L.Turns u σ₀ σ₁ W`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.hasDeriv_amplitudes`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.hasDeriv_amplitudes.{u_1, u_2} {S : Type u_1}
  [MeasurableSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}
  (h : L.Turns u σ₀ σ₁ W) (κ : S) (b : ι) {s : ℝ} (hs : s ∈ Set.Ico σ₀ σ₁) :
  HasDerivWithinAt (PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ b)
    (L.turnRate u s κ (PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ b s)) (Set.Ici s) s
```

Hypotheses:

- `h : L.Turns u σ₀ σ₁ W`
- `hs : s ∈ Set.Ico σ₀ σ₁`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.norm_amplitudes_le`

**The lasers don't add atoms.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.norm_amplitudes_le.{u_1, u_2} {S : Type u_1}
  [MeasurableSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} {σ₀ σ₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}
  (h : L.Turns u σ₀ σ₁ W) (hH : L.Hermitian) {κ : S} (W0 : W σ₀ κ = 1) (b : ι) {s : ℝ}
  (hs : s ∈ Set.Icc σ₀ σ₁) : ‖PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ b s‖ ≤ 1
```

Hypotheses:

- `h : L.Turns u σ₀ σ₁ W`
- `hH : L.Hermitian`
- `W0 : W σ₀ κ = 1`
- `hs : s ∈ Set.Icc σ₀ σ₁`
