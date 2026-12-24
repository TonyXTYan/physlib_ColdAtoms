# The projected Gross-Pitaevskii field and its thermal state

Module `PhyslibColdAtoms.ClassicalField.ThermalField`, source [`PhyslibColdAtoms/ClassicalField/ThermalField.lean`](../../../PhyslibColdAtoms/ClassicalField/ThermalField.lean).

## Overview

A Bose gas at finite temperature is often described by a classical field `ψ = ∑ᵢ cᵢφᵢ` with finitely many
modes `φᵢ`, those with many atoms each. Its energy, counted from the chemical potential `μ`, is

  `K(c) = ∑ᵢ (εᵢ - μ)|cᵢ|² + (g/2) ∫ |ψ|⁴`.

Without damping `iħ dcᵢ/dt = (εᵢ - μ)cᵢ + g ∫ φᵢ* |ψ|²ψ`, the projected Gross-Pitaevskii equation. With
damping and noise it is the simple growth form of the stochastic projected equation.

## Key results

* `integral_norm_sq_field` : `∫ |ψ|² = ∑ᵢ |cᵢ|²`.
* `conjGrad_energy` : `∂K/∂cᵢ*` is the right-hand side of the projected equation.
* `energy_conserved`, `number_conserved` : `K` and the number of atoms do not change.
* `confined` : `K/kT ≥ a|c|² - b` for `g > 0` and **any** `μ`, or for `g = 0` and `μ` below every level. So
  the partition function is finite and all averages exist, condensate or not.
* `virial` : `⟨∑ᵢ (εᵢ - μ)|cᵢ|² + g ∫ |ψ|⁴⟩ = M kT` for `M` modes. The thermal energy depends on the
  number of modes that are kept.
* `mean_normSq_ideal` : without interactions `⟨|cᵢ|²⟩ = kT/(εᵢ - μ)`.
* `mean_normSq_sq_ideal` : and `⟨|cᵢ|⁴⟩ = 2⟨|cᵢ|²⟩²`, the fluctuations of thermal light.
* `thermal_gap` : with damping and noise in every mode there is a rate `λ > 0` at which every solution
  approaches the thermal state, `average_approaches`.

### `PhyslibColdAtoms.ClassicalField.Modes`

Finitely many orthonormal modes with finite `∫ |φᵢ|⁴`, their levels `εᵢ`, the chemical potential and
the coupling `g`.

```lean
structure PhyslibColdAtoms.ClassicalField.Modes.{u_1, u_3} {Ω : Type u_1} [MeasurableSpace Ω]
  (ν : MeasureTheory.Measure Ω) (ι : Type u_3) [DecidableEq ι] : Type (max u_1 u_3)
```

Definition:

```lean
structure Modes (ν : Measure Ω) (ι : Type*) [DecidableEq ι] where
  /-- The mode functions. -/
  φ : ι → Ω → ℂ
  memLp_two : ∀ i, MemLp (φ i) 2 ν
  memLp_four : ∀ i, MemLp (φ i) 4 ν
  orthonormal : ∀ i j, ∫ x, conj (φ i x) * φ j x ∂ν = if i = j then 1 else 0
  /-- The levels. -/
  ε : ι → ℝ
  /-- The chemical potential. -/
  μ : ℝ
  /-- The coupling. -/
  g : ℝ
```

## A. The field

### `PhyslibColdAtoms.ClassicalField.Modes.field`

`ψ = ∑ᵢ cᵢφᵢ`.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.field.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) (x : Ω) : ℂ
```

Definition:

```lean
noncomputable def field (c : ι → ℂ) (x : Ω) : ℂ := ∑ i, c i * F.φ i x
```

### `PhyslibColdAtoms.ClassicalField.Modes.memLp_field`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.memLp_field.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) {p : ENNReal}
  (h : ∀ (i : ι), MeasureTheory.MemLp (F.φ i) p ν) (c : ι → ℂ) : MeasureTheory.MemLp (F.field c) p ν
```

Hypotheses:

- `h : ∀ (i : ι), MeasureTheory.MemLp (F.φ i) p ν`

### `PhyslibColdAtoms.ClassicalField.Modes.field_add_smul`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.field_add_smul.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c v : ι → ℂ) (s : ℝ) (x : Ω) :
  F.field (c + s • v) x = F.field c x + s • F.field v x
```

### `PhyslibColdAtoms.ClassicalField.Modes.field_smul`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.field_smul.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (z : ℂ) (c : ι → ℂ) (x : Ω) :
  F.field (fun i => z * c i) x = z * F.field c x
```

### `PhyslibColdAtoms.ClassicalField.Modes.integral_norm_sq_field`

**The number of atoms is the sum of the occupations**: `∫ |ψ|² = ∑ᵢ |cᵢ|²`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.integral_norm_sq_field.{u_1, u_2} {Ω : Type u_1}
  {ι : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) :
  ∫ (x : Ω), ‖F.field c x‖ ^ 2 ∂ν = PhyslibColdAtoms.ClassicalField.number c
```

## B. The interaction

### `PhyslibColdAtoms.ClassicalField.Modes.quartic`

`∫ |ψ|⁴`.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.quartic.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def quartic (c : ι → ℂ) : ℝ := ∫ x, ‖F.field c x‖ ^ 4 ∂ν
```

### `PhyslibColdAtoms.ClassicalField.Modes.quartic_nonneg`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.quartic_nonneg.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) : 0 ≤ F.quartic c
```

### `PhyslibColdAtoms.ClassicalField.Modes.integrable_pow_four`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.integrable_pow_four.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {ν : MeasureTheory.Measure Ω} {f : Ω → ℂ} (hf : MeasureTheory.MemLp f 4 ν) :
  MeasureTheory.Integrable (fun x => ‖f x‖ ^ 4) ν
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 4 ν`

### `PhyslibColdAtoms.ClassicalField.Modes.integrable_four`

Products of four functions with finite `∫ |f|⁴` can be integrated.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.integrable_four.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {ν : MeasureTheory.Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℂ} (h₁ : MeasureTheory.MemLp f₁ 4 ν)
  (h₂ : MeasureTheory.MemLp f₂ 4 ν) (h₃ : MeasureTheory.MemLp f₃ 4 ν)
  (h₄ : MeasureTheory.MemLp f₄ 4 ν) :
  MeasureTheory.Integrable (fun x => f₁ x * f₂ x * f₃ x * f₄ x) ν
```

Hypotheses:

- `h₁ : MeasureTheory.MemLp f₁ 4 ν`
- `h₂ : MeasureTheory.MemLp f₂ 4 ν`
- `h₃ : MeasureTheory.MemLp f₃ 4 ν`
- `h₄ : MeasureTheory.MemLp f₄ 4 ν`

### `PhyslibColdAtoms.ClassicalField.Modes.four_sums`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.four_sums.{u_2} {ι : Type u_2} [Fintype ι] (a b c d : ι → ℂ) :
  (∑ i, a i) * ((∑ i, b i) * ((∑ i, c i) * ∑ i, d i)) =
    ∑ i, ∑ j, ∑ k, ∑ l, a i * (b j * (c k * d l))
```

### `PhyslibColdAtoms.ClassicalField.Modes.quartic_eq_sum`

`∫ |ψ|⁴` is a polynomial in the amplitudes.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.quartic_eq_sum.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) :
  F.quartic c =
    (∑ i,
        ∑ j,
          ∑ k,
            ∑ l,
              (starRingEnd ℂ) (c i) * (starRingEnd ℂ) (c j) * c k * c l *
                ∫ (x : Ω),
                  (starRingEnd ℂ) (F.φ i x) * (starRingEnd ℂ) (F.φ j x) * F.φ k x * F.φ l x ∂ν).re
```

### `PhyslibColdAtoms.ClassicalField.Modes.temperate_conj_coord`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.temperate_conj_coord.{u_2} {ι : Type u_2} [Fintype ι]
  (i : ι) : Function.HasTemperateGrowth fun c => (starRingEnd ℂ) (c i)
```

### `PhyslibColdAtoms.ClassicalField.Modes.temperate_quartic`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.temperate_quartic.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) : Function.HasTemperateGrowth F.quartic
```

### `PhyslibColdAtoms.ClassicalField.Modes.cubic`

`(φᵢ, |ψ|²ψ) = ∫ φᵢ* |ψ|²ψ`, the interaction term of the projected equation.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.cubic.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def cubic (c : ι → ℂ) (i : ι) : ℂ :=
  ∫ x, conj (F.φ i x) * ((‖F.field c x‖ ^ 2 : ℝ) * F.field c x) ∂ν
```

### `PhyslibColdAtoms.ClassicalField.Modes.integrable_cubic`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.integrable_cubic.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) {f : Ω → ℂ}
  (hf : MeasureTheory.MemLp f 4 ν) :
  MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (f x) * (↑(‖F.field c x‖ ^ 2) * F.field c x)) ν
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 4 ν`

### `PhyslibColdAtoms.ClassicalField.Modes.sum_conj_cubic`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.sum_conj_cubic.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c v : ι → ℂ) :
  ∑ i, (starRingEnd ℂ) (v i) * F.cubic c i =
    ∫ (x : Ω), (starRingEnd ℂ) (F.field v x) * (↑(‖F.field c x‖ ^ 2) * F.field c x) ∂ν
```

### `PhyslibColdAtoms.ClassicalField.Modes.fderiv_quartic`

`d/dc ∫ |ψ|⁴` along `v` is `4 Re ∑ᵢ vᵢ* ∫ φᵢ* |ψ|²ψ`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.fderiv_quartic.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c v : ι → ℂ) :
  (fderiv ℝ F.quartic c) v = 4 * (∑ i, (starRingEnd ℂ) (v i) * F.cubic c i).re
```

### `PhyslibColdAtoms.ClassicalField.Modes.quartic_smul`

Rescaling the field.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.quartic_smul.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (s : ℝ) (c : ι → ℂ) :
  F.quartic (s • c) = s ^ 4 * F.quartic c
```

### `PhyslibColdAtoms.ClassicalField.Modes.quartic_phase`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.quartic_phase.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (θ : ℝ) (c : ι → ℂ) :
  (F.quartic fun i => Complex.exp (↑θ * Complex.I) * c i) = F.quartic c
```

### `PhyslibColdAtoms.ClassicalField.Modes.exists_quartic_ge`

The interaction controls the amplitudes: `∫ |ψ|⁴ ≥ q ‖c‖⁴` with `q > 0`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.exists_quartic_ge.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) :
  ∃ q > 0, ∀ (c : ι → ℂ), q * ‖c‖ ^ 4 ≤ F.quartic c
```

## C. The energy

### `PhyslibColdAtoms.ClassicalField.Modes.energy`

`K(c) = ∑ᵢ (εᵢ - μ)|cᵢ|² + (g/2) ∫ |ψ|⁴`.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.energy.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def energy (c : ι → ℂ) : ℝ := ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g / 2 * F.quartic c
```

### `PhyslibColdAtoms.ClassicalField.Modes.temperate_energy`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.temperate_energy.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) : Function.HasTemperateGrowth F.energy
```

### `PhyslibColdAtoms.ClassicalField.Modes.conjGrad_energy`

**The projected Gross-Pitaevskii equation comes from this energy**:
`∂K/∂cᵢ* = (εᵢ - μ)cᵢ + g ∫ φᵢ* |ψ|²ψ`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.conjGrad_energy.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.conjGrad F.energy c = fun i =>
    ↑(F.ε i - F.μ) * c i + ↑F.g * F.cubic c i
```

### `PhyslibColdAtoms.ClassicalField.Modes.fderiv_energy_self`

`K'(c)c = 2(∑ᵢ (εᵢ - μ)|cᵢ|² + g ∫ |ψ|⁴)`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.fderiv_energy_self.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (c : ι → ℂ) :
  (fderiv ℝ F.energy c) c = 2 * (∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c)
```

### `PhyslibColdAtoms.ClassicalField.Modes.energy_phase`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.energy_phase.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (θ : ℝ) (c : ι → ℂ) :
  (F.energy fun i => Complex.exp (↑θ * Complex.I) * c i) = F.energy c
```

### `PhyslibColdAtoms.ClassicalField.Modes.Solves`

A solution of the projected Gross-Pitaevskii equation
`iħ dcᵢ/dt = (εᵢ - μ)cᵢ + g ∫ φᵢ* |ψ|²ψ`.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.Solves.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hbar : ℝ) (c : ℝ → ι → ℂ) : Prop
```

Definition:

```lean
def Solves (hbar : ℝ) (c : ℝ → ι → ℂ) : Prop :=
  ∀ t i, HasDerivAt (fun t => c t i)
    (-(I / hbar) * ((F.ε i - F.μ : ℝ) * c t i + F.g * F.cubic (c t) i)) t
```

### `PhyslibColdAtoms.ClassicalField.Modes.Solves.hasDerivAt`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.Solves.hasDerivAt.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c)
  (t : ℝ) : HasDerivAt c (PhyslibColdAtoms.ClassicalField.hamiltonField hbar F.energy (c t)) t
```

Hypotheses:

- `h : F.Solves hbar c`

### `PhyslibColdAtoms.ClassicalField.Modes.Solves.const`

A quantity without slope along the motion stays the same.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.Solves.const.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c)
  {A : (ι → ℂ) → ℝ} (hA : Differentiable ℝ A)
  (h0 :
    ∀ (c : ι → ℂ),
      PhyslibColdAtoms.ClassicalField.along
          (PhyslibColdAtoms.ClassicalField.hamiltonField hbar F.energy) A c =
        0)
  (s t : ℝ) : A (c s) = A (c t)
```

Hypotheses:

- `h : F.Solves hbar c`
- `hA : Differentiable ℝ A`
- `h0 : ∀ (c : ι → ℂ), PhyslibColdAtoms.ClassicalField.along (PhyslibColdAtoms.ClassicalField.hamiltonField hbar F.energy) A c = 0`

### `PhyslibColdAtoms.ClassicalField.Modes.energy_conserved`

**The projected equation conserves the energy.**

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.energy_conserved.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c)
  (s t : ℝ) : F.energy (c s) = F.energy (c t)
```

Hypotheses:

- `h : F.Solves hbar c`

### `PhyslibColdAtoms.ClassicalField.Modes.number_conserved`

**The projected equation conserves the number of atoms.**

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.number_conserved.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) {hbar : ℝ} {c : ℝ → ι → ℂ} (h : F.Solves hbar c)
  (s t : ℝ) :
  PhyslibColdAtoms.ClassicalField.number (c s) = PhyslibColdAtoms.ClassicalField.number (c t)
```

Hypotheses:

- `h : F.Solves hbar c`

## D. The thermal state exists

### `PhyslibColdAtoms.ClassicalField.Modes.Stable`

Either the atoms repel each other, or there is no interaction and `μ` is below every level.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.Stable.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) : Prop
```

Definition:

```lean
def Stable : Prop := 0 < F.g ∨ F.g = 0 ∧ ∀ i, F.μ < F.ε i
```

### `PhyslibColdAtoms.ClassicalField.Modes.exists_coercive`

`r ∑ᵢ (εᵢ - μ)|cᵢ|² + s g ∫ |ψ|⁴` grows at least like `a‖c‖²`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.exists_coercive.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hF : F.Stable) {r s : ℝ} (hr : 0 < r)
  (hs : 0 < s) :
  ∃ a > 0,
    ∃ b,
      0 ≤ b ∧
        ∀ (c : ι → ℂ),
          a * ‖c‖ ^ 2 - b ≤ r * ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + s * (F.g * F.quartic c)
```

Hypotheses:

- `hF : F.Stable`
- `hr : 0 < r`
- `hs : 0 < s`

### `PhyslibColdAtoms.ClassicalField.Modes.confined`

**The thermal state of the classical field exists** for repulsive atoms at any `μ`, below or above
the lowest level, and for an ideal gas with `μ` below every level.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.confined.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hF : F.Stable) {kT : ℝ} (hT : 0 < kT) :
  PhyslibColdAtoms.ClassicalField.Confined fun c => kT⁻¹ * F.energy c
```

Hypotheses:

- `hF : F.Stable`
- `hT : 0 < kT`

### `PhyslibColdAtoms.ClassicalField.Modes.virial`

**The virial of the thermal state**: `⟨∑ᵢ (εᵢ - μ)|cᵢ|² + g ∫ |ψ|⁴⟩ = M kT` for `M` modes, at any
strength of the interaction. A simulation can be checked against it, and it shows that the thermal
energy grows with the number of modes that are kept.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.virial.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hF : F.Stable) {kT : ℝ} (hT : 0 < kT) :
  (PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c =>
      ∑ i, (F.ε i - F.μ) * ‖c i‖ ^ 2 + F.g * F.quartic c) =
    ↑(Fintype.card ι) * kT
```

Hypotheses:

- `hF : F.Stable`
- `hT : 0 < kT`

### `PhyslibColdAtoms.ClassicalField.Modes.mean_normSq_ideal`

**Occupation of a mode without interactions**: `⟨|cᵢ|²⟩ = kT/(εᵢ - μ)`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.mean_normSq_ideal.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hg : F.g = 0) (hμ : ∀ (i : ι), F.μ < F.ε i)
  {kT : ℝ} (hT : 0 < kT) (i : ι) :
  (PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c => ‖c i‖ ^ 2) = kT / (F.ε i - F.μ)
```

Hypotheses:

- `hg : F.g = 0`
- `hμ : ∀ (i : ι), F.μ < F.ε i`
- `hT : 0 < kT`

### `PhyslibColdAtoms.ClassicalField.Modes.mean_normSq_sq_ideal`

**Fluctuations of a mode without interactions**: `⟨|cᵢ|⁴⟩ = 2⟨|cᵢ|²⟩²`, so the variance of the
occupation is `n²`. For bosons it is `n² + n`, see `variance_occupation`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.mean_normSq_sq_ideal.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hg : F.g = 0) (hμ : ∀ (i : ι), F.μ < F.ε i)
  {kT : ℝ} (hT : 0 < kT) (i : ι) :
  (PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c => (‖c i‖ ^ 2) ^ 2) =
    2 * (kT / (F.ε i - F.μ)) ^ 2
```

Hypotheses:

- `hg : F.g = 0`
- `hμ : ∀ (i : ι), F.μ < F.ε i`
- `hT : 0 < kT`

## E. The thermal state is reached

### `PhyslibColdAtoms.ClassicalField.Modes.thermal_gap`

**Every solution approaches the thermal state exponentially fast.** With damping and noise in every
mode there is a rate `λ > 0`, the same for all initial states, with
`λ ∫ (f - ⟨f⟩)² e^{-K/kT} ≤ ∑ₖ Dₖ ∫ (∂ₖf)² e^{-K/kT}`. It holds for repulsive atoms at any `μ`, so with a
condensate as well. The proof gives a number for `λ`, but a very small one.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.thermal_gap.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hF : F.Stable) (hbar : ℝ) {kT : ℝ} (hT : 0 < kT)
  {G : ι → ℝ} (hG : ∀ (i : ι), 0 < G i) :
  ∃ lam > 0,
    ∀ (f : (ι → ℂ) → ℝ),
      ContDiff ℝ 1 f →
        PhyslibColdAtoms.ClassicalField.PolyBound f →
          PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f) →
            ∃ z,
              lam * ∫ (c : ι → ℂ), (f c - z) ^ 2 * Real.exp (-(kT⁻¹ * F.energy c)) ≤
                ∑ k,
                  (PhyslibColdAtoms.ClassicalField.growth hbar kT G F.energy).noise k *
                    ∫ (c : ι → ℂ),
                      PhyslibColdAtoms.ClassicalField.along
                            ((PhyslibColdAtoms.ClassicalField.growth hbar kT G F.energy).dir k) f
                            c ^
                          2 *
                        Real.exp (-(kT⁻¹ * F.energy c))
```

Hypotheses:

- `hF : F.Stable`
- `hT : 0 < kT`
- `hG : ∀ (i : ι), 0 < G i`
