# A released matter wave: free flight and free fall

Module `PhyslibColdAtoms.TimeOfFlight.FreeWave`, source [`PhyslibColdAtoms/TimeOfFlight/FreeWave.lean`](../../../PhyslibColdAtoms/TimeOfFlight/FreeWave.lean).

## Overview

An atom is released at `t = 0` with the wave `ψ₀` and then feels nothing but a uniform acceleration
`g`, which may be zero. The space is any finite-dimensional inner product space. The spectrum is
Mathlib's Fourier transform `φ = 𝓕 ψ₀`, a function of `w = p/h` with `h = 2πħ`, and the wave at time
`t` is the sum of plane waves with the phases that free fall gives them.

## Key results

* `wave_solves` : this wave solves `iħ ∂ₜΨ = -(ħ²/2m) ΔΨ - m⟨g,x⟩ Ψ`; `wave_fourier_zero` : it
  starts from `ψ₀`.
* `norm_wave_gravity` : **free fall**, the density at `x` with gravity is the density without at
  `x - ½ t² g`, so gravity moves the cloud and does not change its shape.
* `wave_eq_fresnel` : for `t > 0` the same wave is the integral
  `(m/2πiħt)^{d/2} ∫ e^{im|x-y|²/2ħt} ψ₀(y) dy`.

## Hypotheses

One atom at a time: no interactions. For `wave_solves` the spectrum `φ` and `|w|² φ` are integrable,
for `wave_fourier_zero` and `wave_eq_fresnel` it is enough that `ψ₀` and `φ` are.

### `PhyslibColdAtoms.TimeOfFlight.phase`

The phase at `x`, `t` of the plane wave that starts as `e^{2πi⟨w,x⟩}`, under an acceleration `g`.

```lean
def PhyslibColdAtoms.TimeOfFlight.phase.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (ħ m : ℝ) (g x : V) (t : ℝ) (w : V) : ℝ
```

Definition:

```lean
noncomputable def phase (ħ m : ℝ) (g x : V) (t : ℝ) (w : V) : ℝ :=
  m / ħ * (⟪g, x⟫ * t - ‖g‖ ^ 2 * t ^ 3 / 6) + 2 * π * ⟪w, x⟫ - π * ⟪w, g⟫ * t ^ 2 -
    2 * π ^ 2 * ħ / m * ‖w‖ ^ 2 * t
```

### `PhyslibColdAtoms.TimeOfFlight.wave`

The wave at time `t` whose spectrum at release was `φ`.

```lean
def PhyslibColdAtoms.TimeOfFlight.wave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ħ m : ℝ)
  (g : V) (φ : V → ℂ) (x : V) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def wave (ħ m : ℝ) (g : V) (φ : V → ℂ) (x : V) (t : ℝ) : ℂ :=
  ∫ w, cexp (I * phase ħ m g x t w) * φ w
```

## A. The wave equation

### `PhyslibColdAtoms.TimeOfFlight.wave_solves`

**The wave equation in free fall**: `iħ ∂ₜΨ = -(ħ²/2m) ΔΨ - m⟨g,x⟩ Ψ`, written as
`∂ₜΨ = (iħ/2m) ΔΨ + (im/ħ) ⟨g,x⟩ Ψ`. The Laplacian is the sum of the second derivatives `D₂ i` along
the axes of any orthonormal basis `o`. With `g = 0` this is free flight.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.wave_solves.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : ħ ≠ 0) (hm : m ≠ 0) (g : V) {φ : V → ℂ}
  (h0 : MeasureTheory.Integrable φ MeasureTheory.volume)
  (h2 : MeasureTheory.Integrable (fun w => ‖w‖ ^ 2 * ‖φ w‖) MeasureTheory.volume) {ι : Type u_2}
  [Fintype ι] (o : OrthonormalBasis ι ℝ V) (x : V) (t : ℝ) :
  ∃ D₁ D₂,
    (∀ (i : ι) (s : ℝ),
        HasDerivAt (fun s => PhyslibColdAtoms.TimeOfFlight.wave ħ m g φ (x + s • o i) t) (D₁ i s)
          s) ∧
      (∀ (i : ι) (s : ℝ), HasDerivAt (D₁ i) (D₂ i s) s) ∧
        HasDerivAt (fun t => PhyslibColdAtoms.TimeOfFlight.wave ħ m g φ x t)
          (Complex.I * ↑ħ / (2 * ↑m) * ∑ i, D₂ i 0 +
            Complex.I * ↑m / ↑ħ * ↑(inner ℝ g x) * PhyslibColdAtoms.TimeOfFlight.wave ħ m g φ x t)
          t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : ħ ≠ 0`
- `hm : m ≠ 0`
- `h0 : MeasureTheory.Integrable φ MeasureTheory.volume`
- `h2 : MeasureTheory.Integrable (fun w => ‖w‖ ^ 2 * ‖φ w‖) MeasureTheory.volume`

## B. Start and free fall

### `PhyslibColdAtoms.TimeOfFlight.phase_zero`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.phase_zero.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (ħ m : ℝ) (g x w : V) :
  PhyslibColdAtoms.TimeOfFlight.phase ħ m g x 0 w = 2 * Real.pi * inner ℝ w x
```

### `PhyslibColdAtoms.TimeOfFlight.wave_zero`

At release the wave is the inverse Fourier transform of its spectrum.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.wave_zero.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ħ m : ℝ)
  (g : V) (φ : V → ℂ) (x : V) :
  PhyslibColdAtoms.TimeOfFlight.wave ħ m g φ x 0 = FourierTransformInv.fourierInv φ x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibColdAtoms.TimeOfFlight.wave_fourier_zero`

**The wave starts from `ψ₀`** when its spectrum is `𝓕 ψ₀`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.wave_fourier_zero.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ħ m : ℝ)
  (g : V) {ψ₀ : V → ℂ} (hc : Continuous ψ₀) (h0 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (h1 : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) (x : V) :
  PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier ψ₀) x 0 = ψ₀ x
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hc : Continuous ψ₀`
- `h0 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `h1 : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.wave_gravity`

With gravity the wave is the free wave seen from the falling frame, times a phase.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.wave_gravity.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ħ m : ℝ)
  (g : V) (φ : V → ℂ) (x : V) (t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.wave ħ m g φ x t =
    Complex.exp (Complex.I * ↑(m / ħ * (inner ℝ g x * t - ‖g‖ ^ 2 * t ^ 3 / 6))) *
      PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ (x - (t ^ 2 / 2) • g) t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibColdAtoms.TimeOfFlight.norm_wave_gravity`

**Free fall.** Gravity moves the whole density by `½ t² g` and changes nothing else.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_wave_gravity.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ħ m : ℝ)
  (g : V) (φ : V → ℂ) (x : V) (t : ℝ) :
  ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g φ x t‖ =
    ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ (x - (t ^ 2 / 2) • g) t‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

## C. The Fresnel integral

### `PhyslibColdAtoms.TimeOfFlight.wave_eq_fresnel`

**The Fresnel integral.** For `t > 0` the free wave that starts from `ψ₀` is
`(m/2πiħt)^{d/2} ∫ e^{im|x-y|²/2ħt} ψ₀(y) dy`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.wave_eq_fresnel.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m t : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) {ψ₀ : V → ℂ}
  (h0 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (h1 : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) (x : V) :
  PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 (FourierTransform.fourier ψ₀) x t =
    (↑m / (2 * ↑Real.pi * Complex.I * ↑ħ * ↑t)) ^ (↑(Module.finrank ℝ V) / 2) *
      ∫ (y : V), Complex.exp (Complex.I * ↑(m * ‖x - y‖ ^ 2 / (2 * ħ * t))) * ψ₀ y
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h0 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `h1 : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`
