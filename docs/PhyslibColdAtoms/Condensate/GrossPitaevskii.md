# The Gross-Pitaevskii equation, from the energy

Module `PhyslibColdAtoms.Condensate.GrossPitaevskii`, source [`PhyslibColdAtoms/Condensate/GrossPitaevskii.lean`](../../../PhyslibColdAtoms/Condensate/GrossPitaevskii.lean).

## Overview

`ManyAtoms.tendsto_manyEnergy` gives the energy of many atoms in one state `φ`, normalised to the
number of atoms: `𝓔[φ] = ∫ ((ħ²/2m)|∇φ|² + V|φ|² + ½g|φ|⁴)`. This file derives the equations of
motion that go with it. Write `Hφ = -(ħ²/2m)Δφ + Vφ + g|φ|²φ`.

## Key results

* `hasDerivAt_gpEnergy` : `Hφ` is the gradient of the energy,
  `d/ds 𝓔[φ + sη] = 2 ∫ Re(η* Hφ)` at `s = 0`.
* `stationary_of_minimiser` : a state of lowest energy at fixed number of atoms solves
  `Hφ = μφ` at every point, with `μ = (∫ ((ħ²/2m)|∇φ|² + V|φ|² + g|φ|⁴))/N`. Neither the equation nor
  the chemical potential is put in by hand.
* `stationary_solves` : then `e^{-iμt/ħ}φ` solves the time-dependent equation.
* `number_conserved`, `energy_conserved` : solutions of `iħ∂ₜψ = Hψ` keep `∫|ψ|²` and `𝓔`.

## What is assumed

The time-dependent equation `iħ∂ₜψ = Hψ` is Hamilton's equation for the energy `𝓔`, and as such a
definition here (`IsGPSolution`). That atoms which start in one state stay in one state is not proved;
with interactions it holds only approximately. The minimiser is assumed to exist and to be twice
continuously differentiable (`DiluteGas/GroundLimit` proves both in three dimensions, for `g ≥ 0` and a
continuously differentiable trap that grows at infinity); the potential is continuous. The conservation laws are for solutions that
are twice continuously differentiable and fall off faster than `|x|⁻ᵈ`, together with the derivatives
that occur.

## A. Derivatives

### `PhyslibColdAtoms.GrossPitaevskii.lap`

`Δφ`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.lap {d : ℕ} (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def lap (φ : Pos d → ℂ) (x : Pos d) : ℂ := ∑ a, partialD a (partialD a φ) x
```

### `PhyslibColdAtoms.GrossPitaevskii.gpOperator`

`Hφ = -(ħ²/2m)Δφ + Vφ + g|φ|²φ`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.gpOperator {d : ℕ} (m g : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def gpOperator (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) (x : Pos d) : ℂ :=
  -((ℏ ^ 2 / (2 * m) : ℝ) • lap φ x) + V x • φ x + (g * ‖φ x‖ ^ 2) • φ x
```

### `PhyslibColdAtoms.GrossPitaevskii.contDiff_partialD`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.contDiff_partialD {d : ℕ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 2 φ) (a : Fin d) :
  ContDiff ℝ 1 (PhyslibColdAtoms.ManyAtoms.partialD a φ)
```

Hypotheses:

- `h : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.GrossPitaevskii.continuous_partialD`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.continuous_partialD {d : ℕ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 1 φ) (a : Fin d) :
  Continuous (PhyslibColdAtoms.ManyAtoms.partialD a φ)
```

Hypotheses:

- `h : ContDiff ℝ 1 φ`

### `PhyslibColdAtoms.GrossPitaevskii.continuous_partialD₂`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.continuous_partialD₂ {d : ℕ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 2 φ) (a : Fin d) :
  Continuous (PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD a φ))
```

Hypotheses:

- `h : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.GrossPitaevskii.continuous_lap`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.continuous_lap {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : ContDiff ℝ 2 φ) : Continuous (PhyslibColdAtoms.GrossPitaevskii.lap φ)
```

Hypotheses:

- `h : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.GrossPitaevskii.continuous_gpOperator`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.continuous_gpOperator {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : ContDiff ℝ 2 φ) (hV : Continuous V) :
  Continuous (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ)
```

Hypotheses:

- `h : ContDiff ℝ 2 φ`
- `hV : Continuous V`

### `PhyslibColdAtoms.GrossPitaevskii.partialD_add_smul`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_add_smul {d : ℕ}
  {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {x : PhyslibColdAtoms.ManyAtoms.Pos d}
  (hφ : DifferentiableAt ℝ φ x) (hη : DifferentiableAt ℝ η x) (s : ℝ) (a : Fin d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (φ + s • η) x =
    PhyslibColdAtoms.ManyAtoms.partialD a φ x + s • PhyslibColdAtoms.ManyAtoms.partialD a η x
```

Hypotheses:

- `hφ : DifferentiableAt ℝ φ x`
- `hη : DifferentiableAt ℝ η x`

### `PhyslibColdAtoms.GrossPitaevskii.partialD_const_mul`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_const_mul {d : ℕ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {x : PhyslibColdAtoms.ManyAtoms.Pos d}
  (hφ : DifferentiableAt ℝ φ x) (c : ℂ) (a : Fin d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (fun x => c * φ x) x =
    c * PhyslibColdAtoms.ManyAtoms.partialD a φ x
```

Hypotheses:

- `hφ : DifferentiableAt ℝ φ x`

### `PhyslibColdAtoms.GrossPitaevskii.partialD_comp_support`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_comp_support {d : ℕ}
  {η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : HasCompactSupport η) (a : Fin d) :
  HasCompactSupport (PhyslibColdAtoms.ManyAtoms.partialD a η)
```

Hypotheses:

- `h : HasCompactSupport η`

## B. The gradient of the energy

### `PhyslibColdAtoms.GrossPitaevskii.variation`

`Re((ħ²/2m)∇φ*·∇η + Vφ*η + g|φ|²φ*η)`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.variation {d : ℕ} (m g : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def variation (m g : ℝ) (V : Pos d → ℝ) (φ η : Pos d → ℂ) (x : Pos d) : ℝ :=
  ℏ ^ 2 / (2 * m) * ∑ a, ⟪partialD a φ x, partialD a η x⟫ + V x * ⟪φ x, η x⟫ +
    g * (‖φ x‖ ^ 2 * ⟪φ x, η x⟫)
```

### `PhyslibColdAtoms.GrossPitaevskii.integral_variation`

Integration by parts moves the derivatives from `η` to `φ`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_variation {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η)
  (h1 :
    ∀ (a : Fin d),
      MeasureTheory.Integrable
        (fun x =>
          inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
            (PhyslibColdAtoms.ManyAtoms.partialD a η x))
        MeasureTheory.volume)
  (h2 :
    ∀ (a : Fin d),
      MeasureTheory.Integrable
        (fun x =>
          inner ℝ
            (PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD a φ) x)
            (η x))
        MeasureTheory.volume)
  (h3 :
    ∀ (a : Fin d),
      MeasureTheory.Integrable (fun x => inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x) (η x))
        MeasureTheory.volume)
  (h4 : MeasureTheory.Integrable (fun x => V x * inner ℝ (φ x) (η x)) MeasureTheory.volume)
  (h5 : MeasureTheory.Integrable (fun x => ‖φ x‖ ^ 2 * inner ℝ (φ x) (η x)) MeasureTheory.volume) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), PhyslibColdAtoms.GrossPitaevskii.variation m g V φ η x =
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      inner ℝ (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x) (η x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hη : ContDiff ℝ 1 η`
- `h1 : ∀ (a : Fin d), MeasureTheory.Integrable (fun x => inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x) (PhyslibColdAtoms.ManyAtoms.partialD a η x)) MeasureTheory.volume`
- `h2 : ∀ (a : Fin d), MeasureTheory.Integrable (fun x => inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD a φ) x) (η x)) MeasureTheory.volume`
- `h3 : ∀ (a : Fin d), MeasureTheory.Integrable (fun x => inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x) (η x)) MeasureTheory.volume`
- `h4 : MeasureTheory.Integrable (fun x => V x * inner ℝ (φ x) (η x)) MeasureTheory.volume`
- `h5 : MeasureTheory.Integrable (fun x => ‖φ x‖ ^ 2 * inner ℝ (φ x) (η x)) MeasureTheory.volume`

### `PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy`

States of finite energy.

```lean
structure PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy {d : ℕ} (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : Prop
```

Definition:

```lean
structure FiniteEnergy (V : Pos d → ℝ) (φ : Pos d → ℂ) : Prop where
  number : Integrable fun x => ‖φ x‖ ^ 2
  kinetic : Integrable (gradSq φ)
  potential : Integrable fun x => V x * ‖φ x‖ ^ 2
  interaction : Integrable fun x => ‖φ x‖ ^ 4
```

### `PhyslibColdAtoms.GrossPitaevskii.integral_poly`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_poly {d : ℕ}
  {c₀ c₁ c₂ c₃ c₄ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (h₀ : MeasureTheory.Integrable c₀ MeasureTheory.volume)
  (h₁ : MeasureTheory.Integrable c₁ MeasureTheory.volume)
  (h₂ : MeasureTheory.Integrable c₂ MeasureTheory.volume)
  (h₃ : MeasureTheory.Integrable c₃ MeasureTheory.volume)
  (h₄ : MeasureTheory.Integrable c₄ MeasureTheory.volume) (s : ℝ) :
  MeasureTheory.Integrable (fun x => c₀ x + s * c₁ x + s ^ 2 * c₂ x + s ^ 3 * c₃ x + s ^ 4 * c₄ x)
      MeasureTheory.volume ∧
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        c₀ x + s * c₁ x + s ^ 2 * c₂ x + s ^ 3 * c₃ x + s ^ 4 * c₄ x =
      ((((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), c₀ x) +
              s * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), c₁ x) +
            s ^ 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), c₂ x) +
          s ^ 3 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), c₃ x) +
        s ^ 4 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), c₄ x
```

Hypotheses:

- `h₀ : MeasureTheory.Integrable c₀ MeasureTheory.volume`
- `h₁ : MeasureTheory.Integrable c₁ MeasureTheory.volume`
- `h₂ : MeasureTheory.Integrable c₂ MeasureTheory.volume`
- `h₃ : MeasureTheory.Integrable c₃ MeasureTheory.volume`
- `h₄ : MeasureTheory.Integrable c₄ MeasureTheory.volume`

### `PhyslibColdAtoms.GrossPitaevskii.integrable_of_test`

Everything with a factor `η` is integrable.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integrable_of_test {d : ℕ}
  {η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hc : HasCompactSupport η)
  {F : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hF : Continuous F) (h0 : ∀ x ∉ tsupport η, F x = 0) :
  MeasureTheory.Integrable F MeasureTheory.volume
```

Hypotheses:

- `hc : HasCompactSupport η`
- `hF : Continuous F`
- `h0 : ∀ x ∉ tsupport η, F x = 0`

### `PhyslibColdAtoms.GrossPitaevskii.eta_zero`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.eta_zero {d : ℕ} {η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  {x : PhyslibColdAtoms.ManyAtoms.Pos d} (hx : x ∉ tsupport η) : η x = 0
```

Hypotheses:

- `hx : x ∉ tsupport η`

### `PhyslibColdAtoms.GrossPitaevskii.partialD_eta_zero`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_eta_zero {d : ℕ}
  {η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {x : PhyslibColdAtoms.ManyAtoms.Pos d}
  (hx : x ∉ tsupport η) (a : Fin d) : PhyslibColdAtoms.ManyAtoms.partialD a η x = 0
```

Hypotheses:

- `hx : x ∉ tsupport η`

### `PhyslibColdAtoms.GrossPitaevskii.number_add`

The number of atoms along `φ + sη`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.number_add {d : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η)
  (hc : HasCompactSupport η) (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ) (s : ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖(φ + s • η) x‖ ^ 2 =
    ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2) +
        s * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 2 * inner ℝ (φ x) (η x)) +
      s ^ 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖η x‖ ^ 2
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hη : ContDiff ℝ 1 η`
- `hc : HasCompactSupport η`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`

### `PhyslibColdAtoms.GrossPitaevskii.energy_add`

The energy along `φ + sη` is a polynomial in `s`. Its kinetic and potential part and its
interaction part are listed separately, because they scale differently with the number of atoms.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.energy_add {d : ℕ} {m : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hV : Continuous V)
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ) :
  (∃ p₂,
      ∀ (s : ℝ),
        PhyslibColdAtoms.ManyAtoms.oneBody m V (φ + s • η) =
          PhyslibColdAtoms.ManyAtoms.oneBody m V φ +
              s *
                (2 *
                  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
                    ↑Constants.ℏ ^ 2 / (2 * m) *
                        ∑ a,
                          inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
                            (PhyslibColdAtoms.ManyAtoms.partialD a η x) +
                      V x * inner ℝ (φ x) (η x)) +
            s ^ 2 * p₂) ∧
    (∃ q₂ q₃ q₄,
        ∀ (s : ℝ),
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖(φ + s • η) x‖ ^ 4 =
            (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 4) +
                    s *
                      (4 *
                        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 * inner ℝ (φ x) (η x)) +
                  s ^ 2 * q₂ +
                s ^ 3 * q₃ +
              s ^ 4 * q₄) ∧
      ∀ (s : ℝ), PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V (φ + s • η)
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hη : ContDiff ℝ 1 η`
- `hc : HasCompactSupport η`
- `hV : Continuous V`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`

### `PhyslibColdAtoms.GrossPitaevskii.integral_test`

The first-order change of the energy, after integration by parts.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_test {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hV : Continuous V) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        ↑Constants.ℏ ^ 2 / (2 * m) *
            ∑ a,
              inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
                (PhyslibColdAtoms.ManyAtoms.partialD a η x) +
          V x * inner ℝ (φ x) (η x)) +
      g * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 * inner ℝ (φ x) (η x) =
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      inner ℝ (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x) (η x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hη : ContDiff ℝ 1 η`
- `hc : HasCompactSupport η`
- `hV : Continuous V`

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_gpEnergy`

**`Hφ` is the gradient of the energy**: `d/ds 𝓔[φ + sη] = 2 ∫ Re(η* Hφ)` at `s = 0`, for every
smooth `η` that vanishes far out.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_gpEnergy {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hV : Continuous V)
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ) :
  HasDerivAt (fun s => PhyslibColdAtoms.ManyAtoms.gpEnergy m g V (φ + s • η))
    (2 *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        inner ℝ (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x) (η x))
    0
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hη : ContDiff ℝ 1 η`
- `hc : HasCompactSupport η`
- `hV : Continuous V`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`

## C. The stationary equation

### `PhyslibColdAtoms.GrossPitaevskii.IsMinimiser`

`φ` has the lowest energy among all states with the same number of atoms.

```lean
def PhyslibColdAtoms.GrossPitaevskii.IsMinimiser {d : ℕ} (m g : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : Prop
```

Definition:

```lean
def IsMinimiser (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) : Prop :=
  ∀ χ : Pos d → ℂ, ContDiff ℝ 1 χ → FiniteEnergy V χ → ∫ x, ‖χ x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 →
    gpEnergy m g V φ ≤ gpEnergy m g V χ
```

### `PhyslibColdAtoms.GrossPitaevskii.chemicalPotential`

The chemical potential, `(∫ ((ħ²/2m)|∇φ|² + V|φ|² + g|φ|⁴))/N`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.chemicalPotential {d : ℕ} (m g : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def chemicalPotential (m g : ℝ) (V : Pos d → ℝ) (φ : Pos d → ℂ) : ℝ :=
  (oneBody m V φ + g * ∫ x, ‖φ x‖ ^ 4) / ∫ x, ‖φ x‖ ^ 2
```

### `PhyslibColdAtoms.GrossPitaevskii.rescale`

Changing the number of atoms by a factor `c²`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.rescale {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 1 φ) (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ) (c : ℝ) :
  ContDiff ℝ 1 (c • φ) ∧
    PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V (c • φ) ∧
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖(c • φ) x‖ ^ 2 =
          c ^ 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2 ∧
        PhyslibColdAtoms.ManyAtoms.gpEnergy m g V (c • φ) =
          c ^ 2 * PhyslibColdAtoms.ManyAtoms.oneBody m V φ +
            c ^ 4 * (g / 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 4)
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`

### `PhyslibColdAtoms.GrossPitaevskii.weak_equation`

At a minimiser the gradient of the energy is `μ` times that of the number of atoms.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.weak_equation {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (hV : Continuous V)
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ)
  (hN : 0 < ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2)
  (hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V φ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      inner ℝ (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x) (η x) =
    PhyslibColdAtoms.GrossPitaevskii.chemicalPotential m g V φ *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), inner ℝ (φ x) (η x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hη : ContDiff ℝ 1 η`
- `hc : HasCompactSupport η`
- `hV : Continuous V`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`
- `hN : 0 < ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2`
- `hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V φ`

### `PhyslibColdAtoms.GrossPitaevskii.stationary_of_minimiser`

**The Gross-Pitaevskii equation from the energy.** A twice differentiable state of lowest energy
at fixed number of atoms solves `-(ħ²/2m)Δφ + Vφ + g|φ|²φ = μφ` everywhere, for either sign of `g`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.stationary_of_minimiser {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (hV : Continuous V) (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ)
  (hN : 0 < ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2)
  (hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V φ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x =
    PhyslibColdAtoms.GrossPitaevskii.chemicalPotential m g V φ • φ x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `hV : Continuous V`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V φ`
- `hN : 0 < ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖φ x‖ ^ 2`
- `hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m g V φ`

## D. The time-dependent equation

### `PhyslibColdAtoms.GrossPitaevskii.falloff`

`B(x) = (1 + |x|)⁻ʳ`, integrable for `r > d`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.falloff {d : ℕ} (r : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def falloff (r : ℝ) (x : Pos d) : ℝ := (1 + ‖x‖) ^ (-r)
```

### `PhyslibColdAtoms.GrossPitaevskii.falloff_nonneg`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.falloff_nonneg {d : ℕ} (r : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : 0 ≤ PhyslibColdAtoms.GrossPitaevskii.falloff r x
```

### `PhyslibColdAtoms.GrossPitaevskii.falloff_le_one`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.falloff_le_one {d : ℕ} {r : ℝ} (hr : ↑d < r)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : PhyslibColdAtoms.GrossPitaevskii.falloff r x ≤ 1
```

Hypotheses:

- `hr : ↑d < r`

### `PhyslibColdAtoms.GrossPitaevskii.integrable_falloff`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integrable_falloff {d : ℕ} {r : ℝ} (hr : ↑d < r) :
  MeasureTheory.Integrable (PhyslibColdAtoms.GrossPitaevskii.falloff r) MeasureTheory.volume
```

Hypotheses:

- `hr : ↑d < r`

### `PhyslibColdAtoms.GrossPitaevskii.IsGPSolution`

A solution of `iħ∂ₜψ = -(ħ²/2m)Δψ + Vψ + g|ψ|²ψ` that is twice continuously differentiable and,
near each time, falls off faster than `|x|⁻ᵈ` together with `∂ₐψ`, `∂ₐ²ψ`, `∂ₜψ` and `∂ₜ∂ₐψ`.

```lean
structure PhyslibColdAtoms.GrossPitaevskii.IsGPSolution {d : ℕ} (m g : ℝ)
  (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : Prop
```

Definition:

```lean
structure IsGPSolution (m g : ℝ) (V : Pos d → ℝ) (ψ : ℝ → Pos d → ℂ) : Prop where
  smooth : ContDiff ℝ 2 fun z : ℝ × Pos d => ψ z.1 z.2
  eqn : ∀ t x, I * ℏ * deriv (fun s => ψ s x) t = gpOperator m g V (ψ t) x
  decay : ∀ t, ∃ C r : ℝ, d < r ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖ψ s x‖ ≤ C * falloff r x ∧
    ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x ∧ ∀ a, ‖partialD a (ψ s) x‖ ≤ C * falloff r x ∧
      ‖partialD a (partialD a (ψ s)) x‖ ≤ C * falloff r x ∧
        ‖deriv (fun s => partialD a (ψ s) x) s‖ ≤ C * falloff r x
```

### `PhyslibColdAtoms.GrossPitaevskii.partialD_slice`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_slice {d : ℕ}
  {Φ : ℝ × PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {Φ' : ℝ × PhyslibColdAtoms.ManyAtoms.Pos d →L[ℝ] ℂ}
  {t : ℝ} {x : PhyslibColdAtoms.ManyAtoms.Pos d} (h : HasFDerivAt Φ Φ' (t, x)) (a : Fin d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (fun y => Φ (t, y)) x = Φ' (0, Pi.single a 1)
```

Hypotheses:

- `h : HasFDerivAt Φ Φ' (t, x)`

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_slice`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_slice {d : ℕ}
  {Φ : ℝ × PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {Φ' : ℝ × PhyslibColdAtoms.ManyAtoms.Pos d →L[ℝ] ℂ}
  {t : ℝ} {x : PhyslibColdAtoms.ManyAtoms.Pos d} (h : HasFDerivAt Φ Φ' (t, x)) :
  HasDerivAt (fun s => Φ (s, x)) (Φ' (1, 0)) t
```

Hypotheses:

- `h : HasFDerivAt Φ Φ' (t, x)`

### `PhyslibColdAtoms.GrossPitaevskii.contDiff_slice`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.contDiff_slice {d : ℕ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 2 fun z => ψ z.1 z.2) (t : ℝ) :
  ContDiff ℝ 2 (ψ t)
```

Hypotheses:

- `h : ContDiff ℝ 2 fun z => ψ z.1 z.2`

### `PhyslibColdAtoms.GrossPitaevskii.partialD_eq`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_eq {d : ℕ} {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : ContDiff ℝ 2 fun z => ψ z.1 z.2) (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) (a : Fin d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (ψ t) x =
    (fderiv ℝ (fun z => ψ z.1 z.2) (t, x)) (0, Pi.single a 1)
```

Hypotheses:

- `h : ContDiff ℝ 2 fun z => ψ z.1 z.2`

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_time`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_time {d : ℕ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 2 fun z => ψ z.1 z.2) (t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  HasDerivAt (fun s => ψ s x) ((fderiv ℝ (fun z => ψ z.1 z.2) (t, x)) (1, 0)) t
```

Hypotheses:

- `h : ContDiff ℝ 2 fun z => ψ z.1 z.2`

### `PhyslibColdAtoms.GrossPitaevskii.contDiff_deriv`

`∂ₜψ` is once more differentiable.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.contDiff_deriv {d : ℕ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 2 fun z => ψ z.1 z.2) (t : ℝ) :
  ContDiff ℝ 1 fun x => deriv (fun s => ψ s x) t
```

Hypotheses:

- `h : ContDiff ℝ 2 fun z => ψ z.1 z.2`

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_partialD`

Time and space derivatives commute.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_partialD {d : ℕ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : ContDiff ℝ 2 fun z => ψ z.1 z.2) (t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) (a : Fin d) :
  HasDerivAt (fun s => PhyslibColdAtoms.ManyAtoms.partialD a (ψ s) x)
    (PhyslibColdAtoms.ManyAtoms.partialD a (fun y => deriv (fun s => ψ s y) t) x) t
```

Hypotheses:

- `h : ContDiff ℝ 2 fun z => ψ z.1 z.2`

### `PhyslibColdAtoms.GrossPitaevskii.potential_decay`

`Vψ` falls off as well, by the equation itself.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.potential_decay {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ) (t : ℝ) :
  ∃ C r,
    0 ≤ C ∧
      ↑d < r ∧
        ∀ᶠ (s : ℝ) in nhds t,
          ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
            ‖ψ s x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
              ‖deriv (fun s => ψ s x) s‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
                ‖V x • ψ s x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
                  ∀ (a : Fin d),
                    ‖PhyslibColdAtoms.ManyAtoms.partialD a (ψ s) x‖ ≤
                        C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
                      ‖PhyslibColdAtoms.ManyAtoms.partialD a
                              (PhyslibColdAtoms.ManyAtoms.partialD a (ψ s)) x‖ ≤
                          C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
                        ‖PhyslibColdAtoms.ManyAtoms.partialD a (fun y => deriv (fun s => ψ s y) s)
                              x‖ ≤
                          C * PhyslibColdAtoms.GrossPitaevskii.falloff r x
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ`

### `PhyslibColdAtoms.GrossPitaevskii.integrable_of_decay`

Products of two functions that fall off are integrable.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integrable_of_decay {d : ℕ} {C r : ℝ} (hC : 0 ≤ C) (hr : ↑d < r)
  {u v : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hu : Continuous u) (hv : Continuous v)
  (h1 :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖u x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x)
  (h2 :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖v x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x) :
  MeasureTheory.Integrable (fun x => inner ℝ (u x) (v x)) MeasureTheory.volume ∧
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      |inner ℝ (u x) (v x)| ≤ C ^ 2 * PhyslibColdAtoms.GrossPitaevskii.falloff r x
```

Hypotheses:

- `hC : 0 ≤ C`
- `hr : ↑d < r`
- `hu : Continuous u`
- `hv : Continuous v`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖u x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`
- `h2 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖v x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`

### `PhyslibColdAtoms.GrossPitaevskii.integral_variation_solution`

For a solution, `∫ Re((Hψ)*η)` may be computed by parts for any `η` that falls off like `ψ`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_variation_solution {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ) (hV : Continuous V) (t : ℝ) {C r : ℝ}
  (hC : 0 ≤ C) (hr : ↑d < r)
  (hd :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖ψ t x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
        ‖deriv (fun s => ψ s x) t‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
          ‖V x • ψ t x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
            ∀ (a : Fin d),
              ‖PhyslibColdAtoms.ManyAtoms.partialD a (ψ t) x‖ ≤
                  C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
                ‖PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD a (ψ t))
                        x‖ ≤
                    C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧
                  ‖PhyslibColdAtoms.ManyAtoms.partialD a (fun y => deriv (fun s => ψ s y) t) x‖ ≤
                    C * PhyslibColdAtoms.GrossPitaevskii.falloff r x)
  {η : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hη : ContDiff ℝ 1 η)
  (h1 :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖η x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x)
  (h2 :
    ∀ (a : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖PhyslibColdAtoms.ManyAtoms.partialD a η x‖ ≤
        C * PhyslibColdAtoms.GrossPitaevskii.falloff r x) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      PhyslibColdAtoms.GrossPitaevskii.variation m g V (ψ t) η x =
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      inner ℝ (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V (ψ t) x) (η x)
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ`
- `hV : Continuous V`
- `hC : 0 ≤ C`
- `hr : ↑d < r`
- `hd : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ t x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧ ‖deriv (fun s => ψ s x) t‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧ ‖V x • ψ t x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧ ∀ (a : Fin d), ‖PhyslibColdAtoms.ManyAtoms.partialD a (ψ t) x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧ ‖PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD a (ψ t)) x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x ∧ ‖PhyslibColdAtoms.ManyAtoms.partialD a (fun y => deriv (fun s => ψ s y) t) x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`
- `hη : ContDiff ℝ 1 η`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖η x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`
- `h2 : ∀ (a : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖PhyslibColdAtoms.ManyAtoms.partialD a η x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`

### `PhyslibColdAtoms.GrossPitaevskii.inner_eqn`

The equation, with the time derivative alone on one side of an inner product.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.inner_eqn {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ) (t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) (z : ℂ) :
  inner ℝ (PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V (ψ t) x) z =
    ↑Constants.ℏ * inner ℝ (Complex.I * deriv (fun s => ψ s x) t) z
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ`

### `PhyslibColdAtoms.GrossPitaevskii.number_conserved`

**The number of atoms is conserved.**

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.number_conserved {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ) (hV : Continuous V) (t₁ t₂ : ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ t₁ x‖ ^ 2 =
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ t₂ x‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ`
- `hV : Continuous V`

### `PhyslibColdAtoms.GrossPitaevskii.energy_conserved`

**The Gross-Pitaevskii energy is conserved.**

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.energy_conserved {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ) (hV : Continuous V) (t₁ t₂ : ℝ) :
  PhyslibColdAtoms.ManyAtoms.gpEnergy m g V (ψ t₁) =
    PhyslibColdAtoms.ManyAtoms.gpEnergy m g V (ψ t₂)
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g V ψ`
- `hV : Continuous V`

### `PhyslibColdAtoms.GrossPitaevskii.stationary_solves`

**From the stationary to the time-dependent equation.** If `Hφ = μφ` then `ψ = e^{-iμt/ħ}φ`
solves `iħ∂ₜψ = Hψ`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.stationary_solves {d : ℕ} {m g : ℝ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) {μ : ℝ}
  (h :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x = μ • φ x)
  (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  have ψ := fun t x => Complex.exp (↑(-(μ / ↑Constants.ℏ * t)) * Complex.I) * φ x;
  Complex.I * ↑↑Constants.ℏ * deriv (fun s => ψ s x) t =
    PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V (ψ t) x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `h : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), PhyslibColdAtoms.GrossPitaevskii.gpOperator m g V φ x = μ • φ x`
