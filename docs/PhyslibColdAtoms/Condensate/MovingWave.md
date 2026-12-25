# Waves of permanent form: the identity of Jones and Roberts

Module `PhyslibColdAtoms.Condensate.MovingWave`, source [`PhyslibColdAtoms/Condensate/MovingWave.lean`](../../../PhyslibColdAtoms/Condensate/MovingWave.lean).

## Overview

A disturbance of a uniform condensate that moves with velocity `v` along the axis `a` and keeps its
form, such as a pair of opposite vortices, a vortex ring or a grey soliton, is
`ψ(x, t) = e^{-ig n₀t/ħ} φ(x - v t eₐ)` with

  `-(ħ²/2m) Δφ + g (|φ|² - n₀) φ = -iħ v ∂ₐφ`.

Its energy relative to the uniform gas is `E = ∫ ((ħ²/2m)|∇φ|² + ½g(|φ|² - n₀)²)`. Jones and Roberts
found that this is also

  `E = (ħ²/m) ∫ |∂ₐφ|²`:

the derivative along the motion alone gives the whole energy. The reason is that the stress along `a`
has no divergence, because the force of the moving frame `-iħv ∂ₐφ` does no work on `∂ₐφ`.

## Key results

* `divergence_stress` : `∑ⱼ ∂ⱼ Sₐⱼ = 2 Re((∂ₐφ)* (-(ħ²/2m)Δφ + g(|φ|² - n₀)φ))` for every state.
* `divergence_stress_eq_zero` : it vanishes for a wave of permanent form.
* `energy_eq` : the identity.

## What is assumed

That such a wave exists, is twice continuously differentiable, and comes close enough to the uniform
gas far away that the integrals converge. Any dimension.

## References

* C. A. Jones, P. H. Roberts, *Motions in a Bose condensate: IV. Axisymmetric solitary waves*,
  J. Phys. A 15, 2599 (1982).

### `PhyslibColdAtoms.MovingWave.energyDensity`

Energy density relative to the uniform gas of density `n₀`.

```lean
def PhyslibColdAtoms.MovingWave.energyDensity {d : ℕ} (m g n₀ : ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def energyDensity (m g n₀ : ℝ) (φ : Pos d → ℂ) (x : Pos d) : ℝ :=
  ℏ ^ 2 / (2 * m) * gradSq φ x + g / 2 * (‖φ x‖ ^ 2 - n₀) ^ 2
```

### `PhyslibColdAtoms.MovingWave.stress`

Stress `Sₐⱼ = δₐⱼ ε - (ħ²/m) Re(∂ₐφ* ∂ⱼφ)`.

```lean
def PhyslibColdAtoms.MovingWave.stress {d : ℕ} (m g n₀ : ℝ) (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (a j : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def stress (m g n₀ : ℝ) (φ : Pos d → ℂ) (a j : Fin d) (x : Pos d) : ℝ :=
  (if j = a then energyDensity m g n₀ φ x else 0) -
    ℏ ^ 2 / m * ⟪partialD a φ x, partialD j φ x⟫
```

### `PhyslibColdAtoms.MovingWave.IsMovingWave`

A wave that moves with velocity `v` along `a` and keeps its form.

```lean
def PhyslibColdAtoms.MovingWave.IsMovingWave {d : ℕ} (m g n₀ v : ℝ) (a : Fin d)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : Prop
```

Definition:

```lean
def IsMovingWave (m g n₀ v : ℝ) (a : Fin d) (φ : Pos d → ℂ) : Prop :=
  ∀ x, -((ℏ ^ 2 / (2 * m) : ℝ) • lap φ x) + (g * (‖φ x‖ ^ 2 - n₀)) • φ x =
    -(I * (ℏ * v : ℝ) * partialD a φ x)
```

### `PhyslibColdAtoms.MovingWave.partialR`

Partial derivative of a real function.

```lean
def PhyslibColdAtoms.MovingWave.partialR {d : ℕ} (j : Fin d) (F : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def partialR (j : Fin d) (F : Pos d → ℝ) (x : Pos d) : ℝ :=
  fderiv ℝ F x (Pi.single j 1)
```

### `PhyslibColdAtoms.MovingWave.partialD_comm`

```lean
theorem PhyslibColdAtoms.MovingWave.partialD_comm {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (a j : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD j φ) x =
    PhyslibColdAtoms.ManyAtoms.partialD j (PhyslibColdAtoms.ManyAtoms.partialD a φ) x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.contDiff_inner_partialD`

```lean
theorem PhyslibColdAtoms.MovingWave.contDiff_inner_partialD {d : ℕ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : ContDiff ℝ 2 φ) (a j : Fin d) :
  ContDiff ℝ 1 fun x =>
    inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x) (PhyslibColdAtoms.ManyAtoms.partialD j φ x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.partialR_inner`

```lean
theorem PhyslibColdAtoms.MovingWave.partialR_inner {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (a j b : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.MovingWave.partialR b
      (fun x =>
        inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
          (PhyslibColdAtoms.ManyAtoms.partialD j φ x))
      x =
    inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
        (PhyslibColdAtoms.ManyAtoms.partialD b (PhyslibColdAtoms.ManyAtoms.partialD j φ) x) +
      inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD b (PhyslibColdAtoms.ManyAtoms.partialD a φ) x)
        (PhyslibColdAtoms.ManyAtoms.partialD j φ x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.hasFDerivAt_normSq`

```lean
theorem PhyslibColdAtoms.MovingWave.hasFDerivAt_normSq {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  HasFDerivAt (fun x => ‖φ x‖ ^ 2) (2 • (innerSL ℝ) (φ x) ∘SL fderiv ℝ φ x) x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.contDiff_energyDensity`

```lean
theorem PhyslibColdAtoms.MovingWave.contDiff_energyDensity {d : ℕ} {m g n₀ : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : ContDiff ℝ 2 φ) :
  ContDiff ℝ 1 (PhyslibColdAtoms.MovingWave.energyDensity m g n₀ φ)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.partialR_energyDensity`

```lean
theorem PhyslibColdAtoms.MovingWave.partialR_energyDensity {d : ℕ} {m g n₀ : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : ContDiff ℝ 2 φ) (a : Fin d)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.MovingWave.partialR a (PhyslibColdAtoms.MovingWave.energyDensity m g n₀ φ) x =
    ↑Constants.ℏ ^ 2 / m *
        ∑ j,
          inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD j φ x)
            (PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD j φ) x) +
      2 * (g * (‖φ x‖ ^ 2 - n₀)) * inner ℝ (φ x) (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.divergence_stress`

**Divergence of the stress**, for every state.

```lean
theorem PhyslibColdAtoms.MovingWave.divergence_stress {d : ℕ} {m g n₀ : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (hφ : ContDiff ℝ 2 φ) (a : Fin d)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ∑ j, PhyslibColdAtoms.MovingWave.partialR j (PhyslibColdAtoms.MovingWave.stress m g n₀ φ a j) x =
    2 *
      inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a φ x)
        (-((↑Constants.ℏ ^ 2 / (2 * m)) • PhyslibColdAtoms.GrossPitaevskii.lap φ x) +
          (g * (‖φ x‖ ^ 2 - n₀)) • φ x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.MovingWave.divergence_stress_eq_zero`

**For a wave of permanent form the stress has no divergence.**

```lean
theorem PhyslibColdAtoms.MovingWave.divergence_stress_eq_zero {d : ℕ} {m g n₀ v : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {a : Fin d} (hφ : ContDiff ℝ 2 φ)
  (h : PhyslibColdAtoms.MovingWave.IsMovingWave m g n₀ v a φ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ∑ j, PhyslibColdAtoms.MovingWave.partialR j (PhyslibColdAtoms.MovingWave.stress m g n₀ φ a j) x =
    0
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `h : PhyslibColdAtoms.MovingWave.IsMovingWave m g n₀ v a φ`

### `PhyslibColdAtoms.MovingWave.energy_eq`

**Identity of Jones and Roberts**: the energy of a wave of permanent form is `(ħ²/m) ∫ |∂ₐφ|²`,
with the derivative along its motion alone.

```lean
theorem PhyslibColdAtoms.MovingWave.energy_eq {d : ℕ} {m g n₀ v : ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {a : Fin d} (hφ : ContDiff ℝ 2 φ)
  (h : PhyslibColdAtoms.MovingWave.IsMovingWave m g n₀ v a φ)
  (h1 :
    ∀ (j : Fin d),
      MeasureTheory.Integrable (fun x => x a * PhyslibColdAtoms.MovingWave.stress m g n₀ φ a j x)
        MeasureTheory.volume)
  (h2 :
    ∀ (j : Fin d),
      MeasureTheory.Integrable
        (fun x =>
          x a *
            PhyslibColdAtoms.MovingWave.partialR j (PhyslibColdAtoms.MovingWave.stress m g n₀ φ a j)
              x)
        MeasureTheory.volume)
  (h3 :
    MeasureTheory.Integrable (PhyslibColdAtoms.MovingWave.energyDensity m g n₀ φ)
      MeasureTheory.volume)
  (h4 :
    MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.ManyAtoms.partialD a φ x‖ ^ 2)
      MeasureTheory.volume) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), PhyslibColdAtoms.MovingWave.energyDensity m g n₀ φ x =
    ↑Constants.ℏ ^ 2 / m *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖PhyslibColdAtoms.ManyAtoms.partialD a φ x‖ ^ 2
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `h : PhyslibColdAtoms.MovingWave.IsMovingWave m g n₀ v a φ`
- `h1 : ∀ (j : Fin d), MeasureTheory.Integrable (fun x => x a * PhyslibColdAtoms.MovingWave.stress m g n₀ φ a j x) MeasureTheory.volume`
- `h2 : ∀ (j : Fin d), MeasureTheory.Integrable (fun x => x a * PhyslibColdAtoms.MovingWave.partialR j (PhyslibColdAtoms.MovingWave.stress m g n₀ φ a j) x) MeasureTheory.volume`
- `h3 : MeasureTheory.Integrable (PhyslibColdAtoms.MovingWave.energyDensity m g n₀ φ) MeasureTheory.volume`
- `h4 : MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.ManyAtoms.partialD a φ x‖ ^ 2) MeasureTheory.volume`
